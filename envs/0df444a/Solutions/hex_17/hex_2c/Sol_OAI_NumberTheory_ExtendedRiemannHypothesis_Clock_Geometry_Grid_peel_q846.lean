-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.peel_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:41:11.467664+00:00
-- url     : https://prove2.me/submissions/c5d17077-26ac-401b-aa23-0d72794309a5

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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.UnitInterval
import Definitions.hex_cb.hex_b7.Def_OAIQ846ER020
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_33.hex_73.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_abs_ell_le_q846
import Theorems.hex_87.hex_4d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_output_times_q846
import Theorems.hex_6b.hex_22.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Grid_control_fast_q846
import Theorems.hex_a2.hex_7c.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_ec48090_3697_1_1013_q846
import Theorems.hex_ac.hex_0c.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_rates_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Params

variable (p : Params)

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x

@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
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

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

namespace Frame

variable {p} (c : Frame p)

lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring

lemma ell_add (P Q : Plane) : c.ell (P + Q) = c.ell P + c.ell Q :=
  inner_add_right ..

/-! ## Slope geometry -/

lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)

lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp

lemma ell_bit {P : Plane} (hx : c.Ix.interior P) :
    -(ρ p ^ 2) * P 0 ≤ c.ell P ∧ c.ell P ≤ 0 := by
  rw [c.ell_of_ratio hx.1]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hx.1.le, mul_nonpos_of_nonpos_of_nonneg ?_ hx.1.le⟩
  · apply (le_div_iff₀ c.gap_pos).mpr
    have h : c.Ix.hi - c.Ix.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.nx
    linarith only [h, hx.2.1]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2.2]) c.gap_pos.le

lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht

lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le

private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1

private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates_q846 p, c.ratio_lo]

private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)

lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)

/-- In the bit sector the Euclidean size is controlled by the horizontal coordinate. -/
lemma norm_bit {P : Plane} (hx : c.Ix.interior P) : ‖P‖ ≤ (1 + p.M) * P 0 := by
  have h1 := (lt_div_iff₀ hx.1).mp (c.triple.Mx.1.trans_lt hx.2.1)
  have h2 := (div_lt_iff₀ hx.1).mp (hx.2.2.trans_le c.triple.Mx.2)
  have hp := hx.1
  have hm : 0 ≤ p.M := by linarith only [M_large p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq]
  have : P 1 ^ 2 ≤ (p.M * P 0) ^ 2 := sq_le_sq' (by linarith only [h1]) h2.le
  linarith only [this, mul_nonneg hm (sq_nonneg (P 0))]

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  simp [ends]

/-- Open bins at the end lie inside the open output sector. -/
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times_q846, rates_q846 p]) he).trans hb.1
  | _ => exact hi.elim

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-space decision trees

Sectors, their sides, and a logarithmic-depth binary search tree that sorts
points into bins. Branches may be taken on the boundaries arbitrarily.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)

lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]

lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]

lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Peel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

variable {u : Plane → ℝ}

private theorem ec48090_2907_1_8 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec48090_2907_1_11 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_2907_1_8 p).2

private theorem ec48090_2907_1_33 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec48090_2907_1_20) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec48090_2907_1_20 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_2907_1_20

private theorem ec48090_2907_1_55 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec48090_2907_1_57 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_2907_1_24)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec48090_2907_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_2907_1_24

private theorem ec48090_2907_1_65 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LE.le Real Real.instLE (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec48090_2907_1_72 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec48090_2907_1_20) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec48090_2907_1_20 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec48090_2907_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_2907_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30 ((by decide +kernel))

private theorem ec48090_2907_1_84 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_29 p) ec48090_2907_1_24)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_29 p) ec48090_2907_1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_2907_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_29 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_29 p) → @LE.le Real Real.instLE (ec48090_2907_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_29 p) ec48090_2907_1_24) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_2907_1_29 p) ec48090_2907_1_24 ((by decide +kernel))).2

private theorem ec48090_2907_1_104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_82 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_82 p) ec48090_2907_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_82 p) ec48090_2907_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_2907_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_82 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_82 p) → @LE.le Real Real.instLE (ec48090_2907_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_82 p) ec48090_2907_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_2907_1_82 p) ec48090_2907_1_26 ((by decide +kernel))).2

private theorem ec48090_2907_1_106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec48090_2907_1_94 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec48090_2907_1_94 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec48090_2907_1_8 p).1

private theorem ec48090_2907_1_109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_2907_1_87 (ec48090_2907_1_25 p)) (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_2907_1_87 (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec48090_2907_1_113 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102

private theorem ec48090_2907_1_115 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 ec48090_2907_1_31 ec48090_2907_1_102 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102

private theorem ec48090_2907_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102

private theorem ec48090_2907_1_138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_27 (ec48090_2907_1_129 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)

private theorem ec48090_2907_1_139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)

private theorem ec48090_2907_1_142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)

private theorem ec48090_2907_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_141 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_2907_1_141 p)

private theorem ec48090_2907_1_145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_2907_1_141 p)

private theorem ec48090_2907_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) ec48090_2907_1_64 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) (Nat.mul (Nat.succ n) ec48090_2907_1_64) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_2907_1_141 p) ec48090_2907_1_64

private theorem ec48090_2907_1_164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)).2.2.2.2.2

private theorem ec48090_2907_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LT.lt Real Real.instLT (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)

private theorem ec48090_2907_1_185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec48090_2907_1_183 p P).2.2.2.2

private theorem ec48090_2907_1_197 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 ec48090_2907_1_4 ec48090_2907_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 ec48090_2907_1_4 ec48090_2907_1_56 ec48090_2907_1_73 ec48090_2907_1_115

private theorem ec48090_2907_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) ec48090_2907_1_79 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) ec48090_2907_1_93 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) (Nat.add ec48090_2907_1_79 ec48090_2907_1_93) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_2907_1_141 p) ec48090_2907_1_79 ec48090_2907_1_93

private theorem ec48090_2907_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_2907_1_88 (ec48090_2907_1_170 p P)) (ec48090_2907_1_170 p P) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_2907_1_88 (ec48090_2907_1_170 p P) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec48090_2907_1_237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_27 ec48090_2907_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_2907_1_142 p ec48090_2907_1_10 (ec48090_2907_1_110 p) (ec48090_2907_1_70 p) (ec48090_2907_1_138 p)

private theorem ec48090_2907_1_238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_10 (ec48090_2907_1_70 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_10 (ec48090_2907_1_110 p) (ec48090_2907_1_70 p) (ec48090_2907_1_138 p)

private theorem ec48090_2907_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_23 (ec48090_2907_1_250 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)

private theorem ec48090_2907_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)

private theorem ec48090_2907_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)

private theorem ec48090_2907_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) (ec48090_2907_1_25 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_27 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_2907_1_139 p (nat_lit 1) (ec48090_2907_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_2907_1_238 p)

private theorem ec48090_2907_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_7 (ec48090_2907_1_177 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_7 (ec48090_2907_1_212 p P) (ec48090_2907_1_177 p P) (ec48090_2907_1_254 p P)

private theorem ec48090_2907_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) (Nat.add ec48090_2907_1_63 ec48090_2907_1_60) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_2907_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec48090_2907_1_25 p)) (ec48090_2907_1_110 p) ec48090_2907_1_63 ec48090_2907_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_2907_1_141 p) (ec48090_2907_1_25 p) ec48090_2907_1_53 (nat_lit 1000) (ec48090_2907_1_142 p (nat_lit 1) (ec48090_2907_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_2907_1_238 p))) (ec48090_2907_1_139 p ec48090_2907_1_10 (ec48090_2907_1_110 p) (ec48090_2907_1_70 p) (ec48090_2907_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_2907_1_110 p) (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec48090_2907_1_109 p))

private theorem ec48090_2907_1_315 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_56 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 (Nat.add ec48090_2907_1_76 ec48090_2907_1_89) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_56 (nat_lit 0) (ec48090_2907_1_38 ec48090_2907_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48090_2907_1_111) (ec48090_2907_1_116 ec48090_2907_1_4 ec48090_2907_1_56 ec48090_2907_1_73 ec48090_2907_1_115) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48090_2907_1_111 ec48090_2907_1_76 ec48090_2907_1_89 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48090_2907_1_111 ec48090_2907_1_58 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48090_2907_1_111 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_39 (nat_lit 0) ec48090_2907_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48090_2907_1_111) (ec48090_2907_1_113 (nat_lit 1) ec48090_2907_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_2907_1_197) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48090_2907_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec48090_2907_1_39) ec48090_2907_1_56 ec48090_2907_1_62 ec48090_2907_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48090_2907_1_111 ec48090_2907_1_39 ec48090_2907_1_48 (nat_lit 1000000) (ec48090_2907_1_116 (nat_lit 1) ec48090_2907_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_2907_1_197)) (ec48090_2907_1_113 ec48090_2907_1_4 ec48090_2907_1_56 ec48090_2907_1_73 ec48090_2907_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_2907_1_56 ec48090_2907_1_39 Bool.false (nat_lit 1000000) (nat_lit 0) ec48090_2907_1_33)))

private theorem ec48090_2907_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_56 (ec48090_2907_1_25 p) ec48090_2907_1_315 (ec48090_2907_1_72 p)

private theorem ec48090_2907_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_99 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_98 p) (ec48090_2907_1_99 p) ((ec48090_2907_1_84 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) (ec48090_2907_1_29 p) (ec48090_2907_1_316 p) (ec48090_2907_1_55 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48090_2907_1_99 p) (ec48090_2907_1_98 p) (ec48090_2907_1_57 p))

private theorem ec48090_2907_1_327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_131 (ec48090_2907_1_326 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54734224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54734224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54734224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54734224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54734224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54734224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54734224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54734224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54734224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_15) ec48090_2907_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_2907_1_15)) (Nat.mul n ec48090_2907_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P ec48090_2907_1_15 ec48090_2907_1_162

private theorem ec48090_2907_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_16) ec48090_2907_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_2907_1_16)) (Nat.mul n ec48090_2907_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P ec48090_2907_1_16 ec48090_2907_1_175

private theorem ec48090_2907_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (nat_lit 0) ec48090_2907_1_67 (ec48090_2907_1_144 p) (ec48090_2907_1_237 p) (nat_lit 0) ((by decide +kernel)) (ec48090_2907_1_199 p Bool.true Bool.false (ec48090_2907_1_161 p Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_2907_1_141 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) (nat_lit 0) ec48090_2907_1_45 (ec48090_2907_1_145 p) (ec48090_2907_1_278 p) (ec48090_2907_1_316 p))) (ec48090_2907_1_308 p))

private theorem ec48090_2907_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_2907_1_65 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_99 p) (ec48090_2907_1_21 p) (ec48090_2907_1_322 p) (ec48090_2907_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_2907_1_347 p) (ec48090_2907_1_11 p))

private theorem ec48090_2907_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_130 (ec48090_2907_1_325 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_130 (ec48090_2907_1_103 p) (ec48090_2907_1_325 p P) (ec48090_2907_1_327 p P)

private theorem ec48090_2907_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_128 (ec48090_2907_1_323 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_128 (ec48090_2907_1_51 p) (ec48090_2907_1_323 p P) (ec48090_2907_1_349 p P)

private theorem ec48090_2907_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_128) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_128 (ec48090_2907_1_51 p) (ec48090_2907_1_323 p P) (ec48090_2907_1_349 p P)

private theorem ec48090_2907_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_127 (ec48090_2907_1_321 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_127 ec48090_2907_1_71 (ec48090_2907_1_321 p P) (ec48090_2907_1_350 p P)

private theorem ec48090_2907_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_14 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_125) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_125 (ec48090_2907_1_14 p) (ec48090_2907_1_319 p P) (ec48090_2907_1_352 p P)

private theorem ec48090_2907_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_125 (ec48090_2907_1_319 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_125 (ec48090_2907_1_14 p) (ec48090_2907_1_319 p P) (ec48090_2907_1_352 p P)

private theorem ec48090_2907_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_14 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_125) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_125 (ec48090_2907_1_14 p) (ec48090_2907_1_319 p P) (ec48090_2907_1_352 p P)

private theorem ec48090_2907_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) (Nat.mul (nat_lit 3) ec48090_2907_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_335 p P (ec48090_2907_1_14 p) ec48090_2907_1_207 (nat_lit 3) (ec48090_2907_1_355 p P)

private theorem ec48090_2907_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_124 (ec48090_2907_1_317 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_124 (ec48090_2907_1_47 p) (ec48090_2907_1_317 p P) (ec48090_2907_1_354 p P)

private theorem ec48090_2907_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_124 (ec48090_2907_1_47 p) (ec48090_2907_1_317 p P) (ec48090_2907_1_354 p P)

private theorem ec48090_2907_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_47 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_124 (ec48090_2907_1_47 p) (ec48090_2907_1_317 p P) (ec48090_2907_1_354 p P)

private theorem ec48090_2907_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_14 p)) ec48090_2907_1_206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p))) (Nat.add ec48090_2907_1_205 ec48090_2907_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P (ec48090_2907_1_47 p) (ec48090_2907_1_14 p) ec48090_2907_1_205 ec48090_2907_1_206 (ec48090_2907_1_359 p P)

private theorem ec48090_2907_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_122 (ec48090_2907_1_95 p) (ec48090_2907_1_314 p P) (ec48090_2907_1_357 p P)

private theorem ec48090_2907_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_122 (ec48090_2907_1_314 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_122 (ec48090_2907_1_95 p) (ec48090_2907_1_314 p P) (ec48090_2907_1_357 p P)

private theorem ec48090_2907_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_122 (ec48090_2907_1_95 p) (ec48090_2907_1_314 p P) (ec48090_2907_1_357 p P)

private theorem ec48090_2907_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec48090_2907_1_71 (ec48090_2907_1_51 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_210 ec48090_2907_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P ec48090_2907_1_71 (ec48090_2907_1_51 p) ec48090_2907_1_210 ec48090_2907_1_214 (ec48090_2907_1_330 p P ec48090_2907_1_127 ec48090_2907_1_71 (ec48090_2907_1_321 p P) (ec48090_2907_1_350 p P)) (ec48090_2907_1_328 p P ec48090_2907_1_128 (ec48090_2907_1_51 p) (ec48090_2907_1_323 p P) (ec48090_2907_1_349 p P))

private theorem ec48090_2907_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) ec48090_2907_1_208 → @Eq Real (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_202 ec48090_2907_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) ec48090_2907_1_202 ec48090_2907_1_208 (ec48090_2907_1_361 p P)

private theorem ec48090_2907_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_152 P) ec48090_2907_1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) (Nat.add ec48090_2907_1_203 ec48090_2907_1_187) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_341 p P (ec48090_2907_1_95 p) (ec48090_2907_1_152 P) ec48090_2907_1_203 ec48090_2907_1_187 (ec48090_2907_1_363 p P)

private theorem ec48090_2907_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_210 ec48090_2907_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_364 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec48090_2907_1_56 (ec48090_2907_1_25 p) (ec48090_2907_1_72 p) ec48090_2907_1_315)

private theorem ec48090_2907_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_121 (ec48090_2907_1_313 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_121 (ec48090_2907_1_173 p P) (ec48090_2907_1_313 p P) (ec48090_2907_1_362 p P)

private theorem ec48090_2907_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_173 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_121 (ec48090_2907_1_173 p P) (ec48090_2907_1_313 p P) (ec48090_2907_1_362 p P)

private theorem ec48090_2907_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_121 (ec48090_2907_1_173 p P) (ec48090_2907_1_313 p P) (ec48090_2907_1_362 p P)

private theorem ec48090_2907_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_2907_1_103 p) (ec48090_2907_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_217 ec48090_2907_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (ec48090_2907_1_103 p) (ec48090_2907_1_47 p) ec48090_2907_1_217 ec48090_2907_1_204 (ec48090_2907_1_330 p P ec48090_2907_1_130 (ec48090_2907_1_103 p) (ec48090_2907_1_325 p P) (ec48090_2907_1_327 p P)) (ec48090_2907_1_358 p P)

private theorem ec48090_2907_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_265 Bool.false (nat_lit 240455) (ec48090_2907_1_367 p P)

private theorem ec48090_2907_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_19 ec48090_2907_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) (Nat.add ec48090_2907_1_200 ec48090_2907_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_341 p P (ec48090_2907_1_173 p P) ec48090_2907_1_19 ec48090_2907_1_200 ec48090_2907_1_160 (ec48090_2907_1_370 p P)

private theorem ec48090_2907_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) ec48090_2907_1_247 → @Eq Real (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_201 ec48090_2907_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) ec48090_2907_1_201 ec48090_2907_1_247 (ec48090_2907_1_369 p P)

private theorem ec48090_2907_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_120 (ec48090_2907_1_85 p) (ec48090_2907_1_312 p P) (ec48090_2907_1_368 p P)

private theorem ec48090_2907_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_120 (ec48090_2907_1_312 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_120 (ec48090_2907_1_85 p) (ec48090_2907_1_312 p P) (ec48090_2907_1_368 p P)

private theorem ec48090_2907_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_120 (ec48090_2907_1_85 p) (ec48090_2907_1_312 p P) (ec48090_2907_1_368 p P)

private theorem ec48090_2907_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_217 ec48090_2907_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_371 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_2907_1_99 p) (ec48090_2907_1_21 p) (ec48090_2907_1_106 p) (ec48090_2907_1_322 p))

private theorem ec48090_2907_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_267 ec48090_2907_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_267 ec48090_2907_1_291 Bool.false Bool.false (ec48090_2907_1_372 p P)

private theorem ec48090_2907_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p))) (Nat.mul (nat_lit 60) ec48090_2907_1_194) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P (ec48090_2907_1_85 p) ec48090_2907_1_194 (nat_lit 60) (ec48090_2907_1_375 p P)

private theorem ec48090_2907_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_264 Bool.false (nat_lit 479) (ec48090_2907_1_378 p P)

private theorem ec48090_2907_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_49 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_114 (ec48090_2907_1_49 p) (ec48090_2907_1_310 p P) (ec48090_2907_1_376 p P)

private theorem ec48090_2907_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_49 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_114 (ec48090_2907_1_49 p) (ec48090_2907_1_310 p P) (ec48090_2907_1_376 p P)

private theorem ec48090_2907_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_114 (ec48090_2907_1_310 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_114 (ec48090_2907_1_49 p) (ec48090_2907_1_310 p P) (ec48090_2907_1_376 p P)

private theorem ec48090_2907_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_118 p) ec48090_2907_1_184 → @Eq Real (ec48090_2907_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_198 ec48090_2907_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p)) (ec48090_2907_1_118 p) ec48090_2907_1_198 ec48090_2907_1_184 (ec48090_2907_1_380 p P)

private theorem ec48090_2907_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_266 ec48090_2907_1_284) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_266 ec48090_2907_1_284 Bool.false Bool.false (ec48090_2907_1_381 p P)

private theorem ec48090_2907_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p))) (Nat.mul (nat_lit 500) ec48090_2907_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P (ec48090_2907_1_49 p) ec48090_2907_1_191 (nat_lit 500) (ec48090_2907_1_383 p P)

private theorem ec48090_2907_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_108 (ec48090_2907_1_307 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_108 (ec48090_2907_1_101 p) (ec48090_2907_1_307 p P) (ec48090_2907_1_384 p P)

private theorem ec48090_2907_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_108) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_108 (ec48090_2907_1_101 p) (ec48090_2907_1_307 p P) (ec48090_2907_1_384 p P)

private theorem ec48090_2907_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_101 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_108) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_108 (ec48090_2907_1_101 p) (ec48090_2907_1_307 p P) (ec48090_2907_1_384 p P)

private theorem ec48090_2907_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_101 p) ec48090_2907_1_188 → @Eq Real (ec48090_2907_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_195 ec48090_2907_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p)) (ec48090_2907_1_101 p) ec48090_2907_1_195 ec48090_2907_1_188 (ec48090_2907_1_387 p P)

private theorem ec48090_2907_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_103 p) ec48090_2907_1_218 → @Eq Real (ec48090_2907_1_103 p) (ec48090_2907_1_101 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_189 ec48090_2907_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (ec48090_2907_1_101 p) (ec48090_2907_1_103 p) ec48090_2907_1_189 ec48090_2907_1_218 (ec48090_2907_1_390 p P)

private theorem ec48090_2907_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_107 (ec48090_2907_1_152 P) (ec48090_2907_1_301 p P) (ec48090_2907_1_388 p P)

private theorem ec48090_2907_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_107 (ec48090_2907_1_301 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_107 (ec48090_2907_1_152 P) (ec48090_2907_1_301 p P) (ec48090_2907_1_388 p P)

private theorem ec48090_2907_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_152 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_107 (ec48090_2907_1_152 P) (ec48090_2907_1_301 p P) (ec48090_2907_1_388 p P)

private theorem ec48090_2907_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p))) (Nat.add ec48090_2907_1_205 ec48090_2907_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_360 p P (ec48090_2907_1_353 p P)

private theorem ec48090_2907_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_85 p) ec48090_2907_1_196 → @Eq Real (ec48090_2907_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_262 ec48090_2907_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p)) (ec48090_2907_1_85 p) ec48090_2907_1_262 ec48090_2907_1_196 (ec48090_2907_1_396 p P)

private theorem ec48090_2907_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_105 (ec48090_2907_1_118 p) (ec48090_2907_1_299 p P) (ec48090_2907_1_394 p P)

private theorem ec48090_2907_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_105 (ec48090_2907_1_118 p) (ec48090_2907_1_299 p P) (ec48090_2907_1_394 p P)

private theorem ec48090_2907_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_105 (ec48090_2907_1_299 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_105 (ec48090_2907_1_118 p) (ec48090_2907_1_299 p P) (ec48090_2907_1_394 p P)

private theorem ec48090_2907_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_152 P)) ec48090_2907_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P))) (Nat.add ec48090_2907_1_182 ec48090_2907_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P (ec48090_2907_1_118 p) (ec48090_2907_1_152 P) ec48090_2907_1_182 ec48090_2907_1_186 (ec48090_2907_1_398 p P)

private theorem ec48090_2907_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_103 p) (ec48090_2907_1_101 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_189 ec48090_2907_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_392 p P (ec48090_2907_1_328 p P ec48090_2907_1_130 (ec48090_2907_1_103 p) (ec48090_2907_1_325 p P) (ec48090_2907_1_327 p P))

private theorem ec48090_2907_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_189 ec48090_2907_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_402 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_2907_1_99 p) (ec48090_2907_1_98 p) (ec48090_2907_1_57 p))

private theorem ec48090_2907_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_100 (ec48090_2907_1_292 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_100 (ec48090_2907_1_193 p P) (ec48090_2907_1_292 p P) (ec48090_2907_1_400 p P)

private theorem ec48090_2907_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_193 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_100 (ec48090_2907_1_193 p P) (ec48090_2907_1_292 p P) (ec48090_2907_1_400 p P)

private theorem ec48090_2907_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_193 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_100 (ec48090_2907_1_193 p P) (ec48090_2907_1_292 p P) (ec48090_2907_1_400 p P)

private theorem ec48090_2907_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_202 ec48090_2907_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_365 p P (ec48090_2907_1_356 p P)

private theorem ec48090_2907_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_202 ec48090_2907_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_407 p P (ec48090_2907_1_78 p).2.2.1

private theorem ec48090_2907_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_2907_1_51 p) (ec48090_2907_1_49 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_213 ec48090_2907_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (ec48090_2907_1_51 p) (ec48090_2907_1_49 p) ec48090_2907_1_213 ec48090_2907_1_192 (ec48090_2907_1_351 p P) (ec48090_2907_1_382 p P)

private theorem ec48090_2907_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_213 ec48090_2907_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_409 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_2907_1_25 p) (ec48090_2907_1_29 p) (ec48090_2907_1_55 p) (ec48090_2907_1_316 p))

private theorem ec48090_2907_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_251 Bool.false (nat_lit 479) (ec48090_2907_1_403 p P)

private theorem ec48090_2907_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_216 p P) ec48090_2907_1_147 → @LT.lt Real Real.instLT (ec48090_2907_1_193 p P) (ec48090_2907_1_216 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_178 ec48090_2907_1_147) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_334 p P (ec48090_2907_1_193 p P) (ec48090_2907_1_216 p P) ec48090_2907_1_178 ec48090_2907_1_147 (ec48090_2907_1_406 p P)

private theorem ec48090_2907_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_97 (ec48090_2907_1_290 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_97 ec48090_2907_1_16 (ec48090_2907_1_290 p P) (ec48090_2907_1_404 p P)

private theorem ec48090_2907_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_97 ec48090_2907_1_16 (ec48090_2907_1_290 p P) (ec48090_2907_1_404 p P)

private theorem ec48090_2907_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_97 ec48090_2907_1_16 (ec48090_2907_1_290 p P) (ec48090_2907_1_404 p P)

private theorem ec48090_2907_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 7)) ec48090_2907_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_261 Bool.false (nat_lit 7) (ec48090_2907_1_408 p P)

private theorem ec48090_2907_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 239999)) ec48090_2907_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_252 Bool.false (nat_lit 239999) (ec48090_2907_1_410 p P)

private theorem ec48090_2907_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) (Nat.mul (nat_lit 256) ec48090_2907_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_335 p P ec48090_2907_1_16 ec48090_2907_1_174 (nat_lit 256) (ec48090_2907_1_414 p P)

private theorem ec48090_2907_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16)) (Nat.mul (nat_lit 6) ec48090_2907_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_344 p P (nat_lit 6) (ec48090_2907_1_415 p P)

private theorem ec48090_2907_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16)) (Nat.mul (nat_lit 3) ec48090_2907_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_344 p P (nat_lit 3) (ec48090_2907_1_415 p P)

private theorem ec48090_2907_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_91 ec48090_2907_1_17 (ec48090_2907_1_288 p P) (ec48090_2907_1_413 p P)

private theorem ec48090_2907_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_91 (ec48090_2907_1_288 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_91 ec48090_2907_1_17 (ec48090_2907_1_288 p P) (ec48090_2907_1_413 p P)

private theorem ec48090_2907_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_91 ec48090_2907_1_17 (ec48090_2907_1_288 p P) (ec48090_2907_1_413 p P)

private theorem ec48090_2907_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_260 ec48090_2907_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_260 ec48090_2907_1_293 Bool.false Bool.false (ec48090_2907_1_411 p P)

private theorem ec48090_2907_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_263 ec48090_2907_1_295) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_263 ec48090_2907_1_295 Bool.false Bool.false (ec48090_2907_1_416 p P)

private theorem ec48090_2907_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_258 ec48090_2907_1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_258 ec48090_2907_1_234 Bool.false Bool.false (ec48090_2907_1_417 p P)

private theorem ec48090_2907_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_13 ec48090_2907_1_169 → @Eq Real ec48090_2907_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_181 ec48090_2907_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16) ec48090_2907_1_13 ec48090_2907_1_181 ec48090_2907_1_169 (ec48090_2907_1_419 p P)

private theorem ec48090_2907_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_17 ec48090_2907_1_172 → @Eq Real ec48090_2907_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_180 ec48090_2907_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16) ec48090_2907_1_17 ec48090_2907_1_180 ec48090_2907_1_172 (ec48090_2907_1_420 p P)

private theorem ec48090_2907_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_86 (ec48090_2907_1_285 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_86 ec48090_2907_1_13 (ec48090_2907_1_285 p P) (ec48090_2907_1_422 p P)

private theorem ec48090_2907_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_86 ec48090_2907_1_13 (ec48090_2907_1_285 p P) (ec48090_2907_1_422 p P)

private theorem ec48090_2907_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_86 ec48090_2907_1_13 (ec48090_2907_1_285 p P) (ec48090_2907_1_422 p P)

private theorem ec48090_2907_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_83 (ec48090_2907_1_282 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_83 ec48090_2907_1_15 (ec48090_2907_1_282 p P) (ec48090_2907_1_429 p P)

private theorem ec48090_2907_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_83 ec48090_2907_1_15 (ec48090_2907_1_282 p P) (ec48090_2907_1_429 p P)

private theorem ec48090_2907_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_83 ec48090_2907_1_15 (ec48090_2907_1_282 p P) (ec48090_2907_1_429 p P)

private theorem ec48090_2907_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_15)) (Nat.mul (nat_lit 3) ec48090_2907_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_343 p P (nat_lit 3) (ec48090_2907_1_434 p P)

private theorem ec48090_2907_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_2907_1_15) (Nat.mul (nat_lit 1) ec48090_2907_1_163) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_335 p P ec48090_2907_1_15 ec48090_2907_1_163 (nat_lit 1) (ec48090_2907_1_433 p P)

private theorem ec48090_2907_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_15)) (Nat.mul (nat_lit 6) ec48090_2907_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_343 p P (nat_lit 6) (ec48090_2907_1_434 p P)

private theorem ec48090_2907_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_81 ec48090_2907_1_19 (ec48090_2907_1_279 p P) (ec48090_2907_1_432 p P)

private theorem ec48090_2907_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_81 (ec48090_2907_1_279 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_81 ec48090_2907_1_19 (ec48090_2907_1_279 p P) (ec48090_2907_1_432 p P)

private theorem ec48090_2907_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_81 ec48090_2907_1_19 (ec48090_2907_1_279 p P) (ec48090_2907_1_432 p P)

private theorem ec48090_2907_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_13) ec48090_2907_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13)) (Nat.add ec48090_2907_1_165 ec48090_2907_1_166) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P ec48090_2907_1_42 ec48090_2907_1_13 ec48090_2907_1_165 ec48090_2907_1_166 (ec48090_2907_1_437 p P)

private theorem ec48090_2907_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_17) ec48090_2907_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17)) (Nat.add ec48090_2907_1_168 ec48090_2907_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P ec48090_2907_1_32 ec48090_2907_1_17 ec48090_2907_1_168 ec48090_2907_1_171 (ec48090_2907_1_435 p P)

private theorem ec48090_2907_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_16 ec48090_2907_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) (Nat.add ec48090_2907_1_167 ec48090_2907_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_341 p P ec48090_2907_1_40 ec48090_2907_1_16 ec48090_2907_1_167 ec48090_2907_1_174 (ec48090_2907_1_436 p P)

private theorem ec48090_2907_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_75 ec48090_2907_1_96 (ec48090_2907_1_259 p P) (ec48090_2907_1_439 p P)

private theorem ec48090_2907_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_75 ec48090_2907_1_96 (ec48090_2907_1_259 p P) (ec48090_2907_1_439 p P)

private theorem ec48090_2907_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_75 (ec48090_2907_1_259 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_75 ec48090_2907_1_96 (ec48090_2907_1_259 p P) (ec48090_2907_1_439 p P)

private theorem ec48090_2907_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) ec48090_2907_1_228 → @Eq Real ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_158 ec48090_2907_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) ec48090_2907_1_158 ec48090_2907_1_228 (ec48090_2907_1_438 p P)

private theorem ec48090_2907_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96)) (Nat.mul (nat_lit 594) ec48090_2907_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P ec48090_2907_1_96 ec48090_2907_1_156 (nat_lit 594) (ec48090_2907_1_445 p P)

private theorem ec48090_2907_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_15 ec48090_2907_1_163 → @Eq Real ec48090_2907_1_15 ec48090_2907_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_156 ec48090_2907_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P ec48090_2907_1_96 ec48090_2907_1_15 ec48090_2907_1_156 ec48090_2907_1_163 (ec48090_2907_1_445 p P)

private theorem ec48090_2907_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_69 ec48090_2907_1_18 (ec48090_2907_1_248 p P) (ec48090_2907_1_446 p P)

private theorem ec48090_2907_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_69 (ec48090_2907_1_248 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_69 ec48090_2907_1_18 (ec48090_2907_1_248 p P) (ec48090_2907_1_446 p P)

private theorem ec48090_2907_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_69 ec48090_2907_1_18 (ec48090_2907_1_248 p P) (ec48090_2907_1_446 p P)

private theorem ec48090_2907_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) ec48090_2907_1_179 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_159 ec48090_2907_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) ec48090_2907_1_159 ec48090_2907_1_179 (ec48090_2907_1_448 p P)

private theorem ec48090_2907_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_52) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_52 ec48090_2907_1_12 (ec48090_2907_1_240 p P) (ec48090_2907_1_451 p P)

private theorem ec48090_2907_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_52 (ec48090_2907_1_240 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_52 ec48090_2907_1_12 (ec48090_2907_1_240 p P) (ec48090_2907_1_451 p P)

private theorem ec48090_2907_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_52) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_52 ec48090_2907_1_12 (ec48090_2907_1_240 p P) (ec48090_2907_1_451 p P)

private theorem ec48090_2907_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) (Nat.add ec48090_2907_1_203 ec48090_2907_1_187) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_366 p P (ec48090_2907_1_393 p P)

private theorem ec48090_2907_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_22 (ec48090_2907_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_22 (ec48090_2907_1_216 p P) (ec48090_2907_1_132 p) (ec48090_2907_1_455 p P)

private theorem ec48090_2907_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_216 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_22 (ec48090_2907_1_216 p P) (ec48090_2907_1_132 p) (ec48090_2907_1_455 p P)

private theorem ec48090_2907_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_22 (ec48090_2907_1_216 p P) (ec48090_2907_1_132 p) (ec48090_2907_1_455 p P)

private theorem ec48090_2907_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_71 ec48090_2907_1_209 → @Eq Real ec48090_2907_1_71 ec48090_2907_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_150 ec48090_2907_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P ec48090_2907_1_12 ec48090_2907_1_71 ec48090_2907_1_150 ec48090_2907_1_209 (ec48090_2907_1_456 p P)

private theorem ec48090_2907_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_0 (ec48090_2907_1_123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_0 ec48090_2907_1_39 (ec48090_2907_1_123 p) (ec48090_2907_1_458 p P)

private theorem ec48090_2907_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_0 ec48090_2907_1_39 (ec48090_2907_1_123 p) (ec48090_2907_1_458 p P)

private theorem ec48090_2907_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_0 ec48090_2907_1_39 (ec48090_2907_1_123 p) (ec48090_2907_1_458 p P)

private theorem ec48090_2907_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) ec48090_2907_1_236 → @Eq Real (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_146 ec48090_2907_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) ec48090_2907_1_146 ec48090_2907_1_236 (ec48090_2907_1_459 p P)

private theorem ec48090_2907_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P (nat_lit 1) (ec48090_2907_1_119 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 54734224)) (ec48090_2907_1_462 p P)

private theorem ec48090_2907_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P (nat_lit 1) (ec48090_2907_1_119 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 54734224)) (ec48090_2907_1_462 p P)

private theorem ec48090_2907_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_96 ec48090_2907_1_157 → @Eq Real ec48090_2907_1_96 ec48090_2907_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_143 ec48090_2907_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P ec48090_2907_1_39 ec48090_2907_1_96 ec48090_2907_1_143 ec48090_2907_1_157 (ec48090_2907_1_464 p P)

private theorem ec48090_2907_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add (nat_lit 0) ec48090_2907_1_140) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_334 p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_39 (nat_lit 0) ec48090_2907_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_2907_1_331 p P)) (ec48090_2907_1_463 p P)

private theorem ec48090_2907_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add (nat_lit 0) ec48090_2907_1_140) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_469 p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec48090_2907_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_262 ec48090_2907_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_397 p P (ec48090_2907_1_377 p P)

private theorem ec48090_2907_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_14 p) ec48090_2907_1_207 → @LE.le Real Real.instLE (ec48090_2907_1_119 p) (ec48090_2907_1_14 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_137 ec48090_2907_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (ec48090_2907_1_119 p) (ec48090_2907_1_14 p) ec48090_2907_1_137 ec48090_2907_1_207 (ec48090_2907_1_466 p P)

private theorem ec48090_2907_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18)) (Nat.add ec48090_2907_1_213 ec48090_2907_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P (ec48090_2907_1_51 p) ec48090_2907_1_18 ec48090_2907_1_213 ec48090_2907_1_154 (ec48090_2907_1_351 p P) (ec48090_2907_1_452 p P)

private theorem ec48090_2907_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_195 ec48090_2907_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_391 p P (ec48090_2907_1_389 p P)

private theorem ec48090_2907_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 4794849)) ec48090_2907_1_149) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_149 Bool.true (nat_lit 4794849) (ec48090_2907_1_470 p P)

private theorem ec48090_2907_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_195 ec48090_2907_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_474 p P (ec48090_2907_1_84 p).2.1

private theorem ec48090_2907_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_119 p) ec48090_2907_1_136 → @Eq Real (ec48090_2907_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_243 ec48090_2907_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18) (ec48090_2907_1_119 p) ec48090_2907_1_243 ec48090_2907_1_136 (ec48090_2907_1_473 p P)

private theorem ec48090_2907_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_245 Bool.false (nat_lit 479) (ec48090_2907_1_476 p P)

private theorem ec48090_2907_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_153 ec48090_2907_1_220) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_153 ec48090_2907_1_220 Bool.true Bool.false (ec48090_2907_1_475 p P)

private theorem ec48090_2907_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_198 ec48090_2907_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_385 p P (ec48090_2907_1_399 p P)

private theorem ec48090_2907_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_198 ec48090_2907_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_480 p P (ec48090_2907_1_104 p).2.1

private theorem ec48090_2907_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_262 ec48090_2907_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_471 p P ((ec48090_2907_1_65 p).2.2.2.2.2.2.2.2.2.2.1 (ec48090_2907_1_348 p))

private theorem ec48090_2907_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_246 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_249 ec48090_2907_1_246) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_249 ec48090_2907_1_246 Bool.false Bool.false (ec48090_2907_1_478 p P)

private theorem ec48090_2907_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 7)) ec48090_2907_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_244 Bool.false (nat_lit 7) (ec48090_2907_1_481 p P)

private theorem ec48090_2907_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_71 ec48090_2907_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_150 ec48090_2907_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_461 p P (ec48090_2907_1_328 p P ec48090_2907_1_127 ec48090_2907_1_71 (ec48090_2907_1_321 p P) (ec48090_2907_1_350 p P))

private theorem ec48090_2907_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_150 ec48090_2907_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_485 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec48090_2907_1_56 Bool.false (nat_lit 1000000) (nat_lit 1) ec48090_2907_1_33)

private theorem ec48090_2907_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_286) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_286 Bool.false (nat_lit 479) (ec48090_2907_1_482 p P)

private theorem ec48090_2907_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_239 Bool.false (nat_lit 240455) (ec48090_2907_1_486 p P)

private theorem ec48090_2907_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_224 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_287 ec48090_2907_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_287 ec48090_2907_1_224 Bool.false Bool.true (ec48090_2907_1_487 p P)

private theorem ec48090_2907_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P))) (Nat.add ec48090_2907_1_182 ec48090_2907_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_401 p P (ec48090_2907_1_395 p P)

private theorem ec48090_2907_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_242 ec48090_2907_1_269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_242 ec48090_2907_1_269 Bool.false Bool.false (ec48090_2907_1_488 p P)

private theorem ec48090_2907_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_193 p P) ec48090_2907_1_176 → @Eq Real (ec48090_2907_1_193 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_241 ec48090_2907_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P)) (ec48090_2907_1_193 p P) ec48090_2907_1_241 ec48090_2907_1_176 (ec48090_2907_1_490 p P)

private theorem ec48090_2907_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) (Nat.add ec48090_2907_1_200 ec48090_2907_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_373 p P (ec48090_2907_1_440 p P)

private theorem ec48090_2907_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_2907_1_119 p) (ec48090_2907_1_14 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_137 ec48090_2907_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_472 p P (ec48090_2907_1_355 p P)

private theorem ec48090_2907_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_137 ec48090_2907_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_494 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_2907_1_110 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_2907_1_11 p) (ec48090_2907_1_347 p))

private theorem ec48090_2907_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_201 ec48090_2907_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_374 p P (ec48090_2907_1_457 p P)

private theorem ec48090_2907_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_232) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_232 Bool.false (nat_lit 455) (ec48090_2907_1_495 p P)

private theorem ec48090_2907_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_180 ec48090_2907_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_428 p P (ec48090_2907_1_423 p P)

private theorem ec48090_2907_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_180 ec48090_2907_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_498 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_2907_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_231 Bool.false (nat_lit 455) (ec48090_2907_1_499 p P)

private theorem ec48090_2907_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_181 ec48090_2907_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_427 p P (ec48090_2907_1_431 p P)

private theorem ec48090_2907_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_181 ec48090_2907_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_501 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_2907_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_230 Bool.false (nat_lit 240455) (ec48090_2907_1_502 p P)

private theorem ec48090_2907_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_235 ec48090_2907_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_235 ec48090_2907_1_229 Bool.false Bool.false (ec48090_2907_1_500 p P)

private theorem ec48090_2907_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) (Nat.add ec48090_2907_1_167 ec48090_2907_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_443 p P (ec48090_2907_1_414 p P)

private theorem ec48090_2907_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17)) (Nat.add ec48090_2907_1_168 ec48090_2907_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_442 p P (ec48090_2907_1_421 p P)

private theorem ec48090_2907_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_233 ec48090_2907_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_233 ec48090_2907_1_289 Bool.false Bool.false (ec48090_2907_1_503 p P)

private theorem ec48090_2907_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_18 ec48090_2907_1_155 → @Eq Real ec48090_2907_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_227 ec48090_2907_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17) ec48090_2907_1_18 ec48090_2907_1_227 ec48090_2907_1_155 (ec48090_2907_1_506 p P)

private theorem ec48090_2907_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13)) (Nat.add ec48090_2907_1_165 ec48090_2907_1_166) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_441 p P (ec48090_2907_1_430 p P)

private theorem ec48090_2907_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_159 ec48090_2907_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_453 p P (ec48090_2907_1_418 p P)

private theorem ec48090_2907_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_159 ec48090_2907_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_510 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec48090_2907_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec48090_2907_1_193 p P) (ec48090_2907_1_216 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_178 ec48090_2907_1_147) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_412 p P (ec48090_2907_1_460 p P)

private theorem ec48090_2907_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_12 ec48090_2907_1_151 → @Eq Real ec48090_2907_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_225 ec48090_2907_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13) ec48090_2907_1_12 ec48090_2907_1_225 ec48090_2907_1_151 (ec48090_2907_1_509 p P)

private theorem ec48090_2907_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 5640)) ec48090_2907_1_226) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_226 Bool.false (nat_lit 5640) (ec48090_2907_1_511 p P)

private theorem ec48090_2907_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_15 ec48090_2907_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_156 ec48090_2907_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_449 p P (ec48090_2907_1_433 p P)

private theorem ec48090_2907_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_156 ec48090_2907_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_515 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec48090_2907_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 1444095)) ec48090_2907_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_221 Bool.false (nat_lit 1444095) (ec48090_2907_1_516 p P)

private theorem ec48090_2907_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_96 ec48090_2907_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_143 ec48090_2907_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_468 p P (ec48090_2907_1_444 p P)

private theorem ec48090_2907_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_143 ec48090_2907_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_518 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_2907_1_96 ec48090_2907_1_39 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec48090_2907_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_193 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_241 ec48090_2907_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_492 p P (ec48090_2907_1_405 p P)

private theorem ec48090_2907_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 4794849)) ec48090_2907_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_219 Bool.false (nat_lit 4794849) (ec48090_2907_1_519 p P)

private theorem ec48090_2907_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_243 ec48090_2907_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_477 p P (ec48090_2907_1_467 p P)

private theorem ec48090_2907_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_258 ec48090_2907_1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_426 p P (ec48090_2907_1_497 p P)

private theorem ec48090_2907_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_243 ec48090_2907_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_522 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_2907_1_110 p) (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec48090_2907_1_109 p) ((by decide +kernel))).1 (ec48090_2907_1_316 p))

private theorem ec48090_2907_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_275 Bool.false (nat_lit 455) (ec48090_2907_1_524 p P)

private theorem ec48090_2907_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_277 ec48090_2907_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_277 ec48090_2907_1_300 Bool.false Bool.false (ec48090_2907_1_525 p P)

private theorem ec48090_2907_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_146 ec48090_2907_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_465 p P (ec48090_2907_1_493 p P)

private theorem ec48090_2907_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_249 ec48090_2907_1_246) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_483 p P (ec48090_2907_1_484 p P)

private theorem ec48090_2907_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_158 ec48090_2907_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_447 p P (ec48090_2907_1_505 p P)

private theorem ec48090_2907_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_158 ec48090_2907_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_529 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_2907_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 7)) ec48090_2907_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_272 Bool.false (nat_lit 7) (ec48090_2907_1_530 p P)

private theorem ec48090_2907_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_223 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_274 ec48090_2907_1_223) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_274 ec48090_2907_1_223 Bool.false Bool.false (ec48090_2907_1_531 p P)

private theorem ec48090_2907_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_227 ec48090_2907_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_508 p P (ec48090_2907_1_450 p P)

private theorem ec48090_2907_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_227 ec48090_2907_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_2907_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_270 Bool.false (nat_lit 455) (ec48090_2907_1_534 p P)

private theorem ec48090_2907_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_225 ec48090_2907_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_513 p P (ec48090_2907_1_454 p P)

private theorem ec48090_2907_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_225 ec48090_2907_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_536 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_2907_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_271 ec48090_2907_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_271 ec48090_2907_1_294 Bool.false Bool.false (ec48090_2907_1_535 p P)

private theorem ec48090_2907_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_267 ec48090_2907_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_379 p P (ec48090_2907_1_523 p P)

private theorem ec48090_2907_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_268 Bool.false (nat_lit 240455) (ec48090_2907_1_537 p P)

private theorem ec48090_2907_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_260 ec48090_2907_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_424 p P (ec48090_2907_1_528 p P)

private theorem ec48090_2907_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_153 ec48090_2907_1_220) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_479 p P (ec48090_2907_1_521 p P)

private theorem ec48090_2907_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_235 ec48090_2907_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_504 p P (ec48090_2907_1_514 p P)

private theorem ec48090_2907_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_242 ec48090_2907_1_269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_491 p P (ec48090_2907_1_540 p P)

private theorem ec48090_2907_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_274 ec48090_2907_1_223) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_532 p P (ec48090_2907_1_517 p P)

private theorem ec48090_2907_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_263 ec48090_2907_1_295) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_425 p P (ec48090_2907_1_544 p P)

private theorem ec48090_2907_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_305 ec48090_2907_1_306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_305 ec48090_2907_1_306 Bool.false Bool.false (ec48090_2907_1_546 p P)

private theorem ec48090_2907_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_233 ec48090_2907_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_507 p P (ec48090_2907_1_543 p P)

private theorem ec48090_2907_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_298 ec48090_2907_1_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_298 ec48090_2907_1_303 Bool.false Bool.false (ec48090_2907_1_548 p P)

private theorem ec48090_2907_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_271 ec48090_2907_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_538 p P (ec48090_2907_1_545 p P)

private theorem ec48090_2907_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_298 ec48090_2907_1_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_549 p P (ec48090_2907_1_539 p P)

private theorem ec48090_2907_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_320 ec48090_2907_1_342) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_320 ec48090_2907_1_342 Bool.false Bool.true (ec48090_2907_1_551 p P)

private theorem ec48090_2907_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_305 ec48090_2907_1_306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_547 p P (ec48090_2907_1_550 p P)

private theorem ec48090_2907_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_2907_1_88 (ec48090_2907_1_170 p P)) (ec48090_2907_1_170 p P) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_211 p P

private theorem ec48090_2907_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_256 p P

private theorem ec48090_2907_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_185 p P

private theorem ec48090_2907_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_164 p P

private theorem ec48090_2907_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P

private theorem ec48090_2907_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_7 (ec48090_2907_1_177 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_304 p P

private theorem ec48090_2907_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_23 (ec48090_2907_1_250 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_254 p P

private theorem ec48090_2907_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P

private theorem ec48090_2907_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_257 p P

private theorem ec48090_2907_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → @LT.lt Real Real.instLT (ec48090_2907_1_563 p P) (ec48090_2907_1_567 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48090_2907_1_567 p P) (ec48090_2907_1_563 p P) h

private theorem ec48090_2907_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_558 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (Nat.add ec48090_2907_1_74 ec48090_2907_1_90) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_558 p P) (nat_lit 0) (ec48090_2907_1_41 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_2907_1_564 p P)) (ec48090_2907_1_566 p P (nat_lit 1) (ec48090_2907_1_558 p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec48090_2907_1_561 p P)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_2907_1_564 p P) ec48090_2907_1_74 ec48090_2907_1_90 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_2907_1_564 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_567 p P) (nat_lit 0) ec48090_2907_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_2907_1_564 p P)) (ec48090_2907_1_555 p P ec48090_2907_1_7 (ec48090_2907_1_567 p P) (ec48090_2907_1_560 p P) (ec48090_2907_1_562 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_563 p P) (ec48090_2907_1_567 p P) ((ec48090_2907_1_556 p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec48090_2907_1_82 p) ec48090_2907_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1 (@norm_nonneg OAI.NumberTheory.Transcendence.Tensor.Plane ec48090_2907_1_134 P)) (ec48090_2907_1_568 p P h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_2907_1_564 p P) (ec48090_2907_1_567 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48090_2907_1_558 p P)) ec48090_2907_1_66 ec48090_2907_1_61 (ec48090_2907_1_566 p P ec48090_2907_1_7 (ec48090_2907_1_567 p P) (ec48090_2907_1_560 p P) (ec48090_2907_1_562 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_2907_1_564 p P) (ec48090_2907_1_558 p P) ec48090_2907_1_50 (nat_lit 10) (ec48090_2907_1_555 p P (nat_lit 1) (ec48090_2907_1_558 p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec48090_2907_1_561 p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_2907_1_567 p P) (ec48090_2907_1_558 p P) Bool.false (nat_lit 10) (nat_lit 0) (ec48090_2907_1_554 p P))))

private theorem ec48090_2907_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ (ec48090_2907_1_183 p P).1 ((ec48090_2907_1_104 p).1 (ec48090_2907_1_348 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_2907_1_148 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_2907_1_148 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_2907_1_558 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec48090_2907_1_557 p P).1 ((ec48090_2907_1_78 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (nat_lit 0) ec48090_2907_1_67 (ec48090_2907_1_144 p) (ec48090_2907_1_237 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec48090_2907_1_199 p Bool.false Bool.false (ec48090_2907_1_161 p Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_2907_1_141 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) (nat_lit 0) ec48090_2907_1_45 (ec48090_2907_1_145 p) (ec48090_2907_1_278 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec48090_2907_1_308 p))) (ec48090_2907_1_11 p)))) (ec48090_2907_1_569 p P h)))

private theorem ec48090_2907_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (Nat.add ec48090_2907_1_345 ec48090_2907_1_346) (ec48090_2907_1_565 p P ec48090_2907_1_345 ec48090_2907_1_346 Bool.true Bool.true (ec48090_2907_1_565 p P ec48090_2907_1_318 ec48090_2907_1_324 Bool.true Bool.false (ec48090_2907_1_565 p P ec48090_2907_1_297 ec48090_2907_1_302 Bool.true Bool.false (ec48090_2907_1_565 p P ec48090_2907_1_281 ec48090_2907_1_253 Bool.false Bool.true (ec48090_2907_1_559 p P ec48090_2907_1_280 Bool.false (nat_lit 7) (ec48090_2907_1_520 p P ((ec48090_2907_1_556 p P).2.2.2.2.2.2.1 (ec48090_2907_1_570 p P h)))) (ec48090_2907_1_542 p P)) (ec48090_2907_1_541 p P)) (ec48090_2907_1_553 p P)) (ec48090_2907_1_552 p P (ec48090_2907_1_565 p P ec48090_2907_1_311 ec48090_2907_1_309 Bool.false Bool.true (ec48090_2907_1_526 p P (ec48090_2907_1_386 p P (ec48090_2907_1_559 p P ec48090_2907_1_283 Bool.false (nat_lit 7) (ec48090_2907_1_496 p P ((ec48090_2907_1_557 p P).2.2.2.2.2.1 (ec48090_2907_1_569 p P h)))))) (ec48090_2907_1_565 p P ec48090_2907_1_276 ec48090_2907_1_296 Bool.false Bool.true (ec48090_2907_1_559 p P ec48090_2907_1_273 Bool.false (nat_lit 7) (ec48090_2907_1_527 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_2907_1_567 p P) (ec48090_2907_1_558 p P) Bool.false (nat_lit 10) (nat_lit 1) (ec48090_2907_1_554 p P) ((by decide +kernel))).1 (ec48090_2907_1_569 p P h)))) (ec48090_2907_1_489 p P (ec48090_2907_1_559 p P ec48090_2907_1_222 Bool.true (nat_lit 7) (ec48090_2907_1_512 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec48090_2907_1_563 p P) (ec48090_2907_1_567 p P) (ec48090_2907_1_568 p P h) (ec48090_2907_1_570 p P h))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le_q846 P)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ ≤ _ := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) (ec48090_2907_1_571 p P))
  · exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P))) fun (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2)
    (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1 (@norm_nonneg OAI.NumberTheory.Transcendence.Tensor.Plane
    (@SeminormedAddCommGroup.toSeminormedAddGroup OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.seminormedAddCommGroup (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ @NonUnitalSeminormedRing.toSeminormedAddCommGroup Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))) P)))) ((by decide +kernel)))

private theorem ec48090_3697_1_17 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec48090_3697_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec48090_3697_1_35) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec48090_3697_1_35 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_3697_1_35

private theorem ec48090_3697_1_92 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec48090_3697_1_102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_3697_1_38)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec48090_3697_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_3697_1_38

private theorem ec48090_3697_1_133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec48090_3697_1_35) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec48090_3697_1_35 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec48090_3697_1_167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_43 p) ec48090_3697_1_38)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_43 p) ec48090_3697_1_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_3697_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_43 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LE.le Real Real.instLE (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_43 p) ec48090_3697_1_38) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_3697_1_43 p) ec48090_3697_1_38 ((by decide +kernel))).2

private theorem ec48090_3697_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3697_1_89 (ec48090_3697_1_41 p)) (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3697_1_89 (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_3697_1_44)

private theorem ec48090_3697_1_206 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48090_3697_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec48090_3697_1_51)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_3697_1_101 ec48090_3697_1_51 Bool.false (nat_lit 1000000) (nat_lit 0) ec48090_3697_1_57

private theorem ec48090_3697_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec48090_3697_1_177 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec48090_3697_1_177 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec48090_3697_1_17 p).1

private theorem ec48090_3697_1_230 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 ec48090_3697_1_34 ec48090_3697_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205

private theorem ec48090_3697_1_237 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205

private theorem ec48090_3697_1_238 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205

private theorem ec48090_3697_1_345 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 ec48090_3697_1_2 ec48090_3697_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 ec48090_3697_1_2 ec48090_3697_1_101 ec48090_3697_1_138 ec48090_3697_1_230

private theorem ec48090_3697_1_578 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 (Nat.add ec48090_3697_1_148 ec48090_3697_1_179) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_101 (nat_lit 0) (ec48090_3697_1_49 ec48090_3697_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48090_3697_1_233) (ec48090_3697_1_238 ec48090_3697_1_2 ec48090_3697_1_101 ec48090_3697_1_138 ec48090_3697_1_230) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48090_3697_1_233 ec48090_3697_1_148 ec48090_3697_1_179 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48090_3697_1_233 ec48090_3697_1_110 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48090_3697_1_233 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_51 (nat_lit 0) ec48090_3697_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48090_3697_1_233) (ec48090_3697_1_237 (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_3697_1_345) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48090_3697_1_233 ec48090_3697_1_99 ec48090_3697_1_101 ec48090_3697_1_120 ec48090_3697_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48090_3697_1_233 ec48090_3697_1_51 ec48090_3697_1_79 (nat_lit 1000000) (ec48090_3697_1_238 (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_3697_1_345)) (ec48090_3697_1_237 ec48090_3697_1_2 ec48090_3697_1_101 ec48090_3697_1_138 ec48090_3697_1_230) ec48090_3697_1_206))

private theorem ec48090_3697_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_47 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_101 (ec48090_3697_1_47 p) ec48090_3697_1_578 (ec48090_3697_1_133 p)

private theorem ec48090_3697_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_43 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_47 p) (ec48090_3697_1_43 p) (ec48090_3697_1_580 p) (ec48090_3697_1_92 p)

private theorem ec48090_3697_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_198 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_197 p) (ec48090_3697_1_198 p) ((ec48090_3697_1_167 p).1 (ec48090_3697_1_582 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48090_3697_1_198 p) (ec48090_3697_1_197 p) (ec48090_3697_1_102 p))

private theorem ec48090_3697_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_41 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_198 p) (ec48090_3697_1_41 p) (ec48090_3697_1_586 p) (ec48090_3697_1_218 p)

private theorem ec48090_3697_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1138184144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1138184144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1138184144) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1138184144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1138184144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1138184144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1138184144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1138184144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1138184144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_27 ec48090_3697_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3697_1_27) (Nat.mul n ec48090_3697_1_417) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_636 p Q ec48090_3697_1_27 ec48090_3697_1_417

private theorem ec48090_3697_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_326 (ec48090_3697_1_619 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_326 (ec48090_3697_1_234 p) (ec48090_3697_1_619 p Q) (ec48090_3697_1_627 p Q)

private theorem ec48090_3697_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_323 (ec48090_3697_1_618 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_323 ec48090_3697_1_20 (ec48090_3697_1_618 p Q) (ec48090_3697_1_648 p Q)

private theorem ec48090_3697_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_321 (ec48090_3697_1_617 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_321 (ec48090_3697_1_70 p) (ec48090_3697_1_617 p Q) (ec48090_3697_1_655 p Q)

private theorem ec48090_3697_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_316 (ec48090_3697_1_616 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_316 (ec48090_3697_1_224 p) (ec48090_3697_1_616 p Q) (ec48090_3697_1_660 p Q)

private theorem ec48090_3697_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_308 (ec48090_3697_1_615 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_308 (ec48090_3697_1_199 p) (ec48090_3697_1_615 p Q) (ec48090_3697_1_665 p Q)

private theorem ec48090_3697_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_305 (ec48090_3697_1_613 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_305 (ec48090_3697_1_294 p) (ec48090_3697_1_613 p Q) (ec48090_3697_1_671 p Q)

private theorem ec48090_3697_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_303 (ec48090_3697_1_612 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_303 (ec48090_3697_1_297 p) (ec48090_3697_1_612 p Q) (ec48090_3697_1_675 p Q)

private theorem ec48090_3697_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_301) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_301 ec48090_3697_1_29 (ec48090_3697_1_610 p Q) (ec48090_3697_1_683 p Q)

private theorem ec48090_3697_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_301 (ec48090_3697_1_610 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_301 ec48090_3697_1_29 (ec48090_3697_1_610 p Q) (ec48090_3697_1_683 p Q)

private theorem ec48090_3697_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_300 (ec48090_3697_1_609 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_300 ec48090_3697_1_27 (ec48090_3697_1_609 p Q) (ec48090_3697_1_690 p Q)

private theorem ec48090_3697_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_300) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_300 ec48090_3697_1_27 (ec48090_3697_1_609 p Q) (ec48090_3697_1_690 p Q)

private theorem ec48090_3697_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48090_3697_1_27) (Nat.mul (nat_lit 2) ec48090_3697_1_417) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_639 p Q (nat_lit 2) (ec48090_3697_1_696 p Q)

private theorem ec48090_3697_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_296 (ec48090_3697_1_608 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_296 (ec48090_3697_1_322 p) (ec48090_3697_1_608 p Q) (ec48090_3697_1_694 p Q)

private theorem ec48090_3697_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_29 ec48090_3697_1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) (Nat.add ec48090_3697_1_423 ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q ec48090_3697_1_55 ec48090_3697_1_29 ec48090_3697_1_423 ec48090_3697_1_420 (ec48090_3697_1_701 p Q)

private theorem ec48090_3697_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_292 (ec48090_3697_1_607 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_292 ec48090_3697_1_30 (ec48090_3697_1_607 p Q) (ec48090_3697_1_703 p Q)

private theorem ec48090_3697_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_292 ec48090_3697_1_30 (ec48090_3697_1_607 p Q) (ec48090_3697_1_703 p Q)

private theorem ec48090_3697_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) ec48090_3697_1_509 → @Eq Real ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_409 ec48090_3697_1_509) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) ec48090_3697_1_409 ec48090_3697_1_509 (ec48090_3697_1_713 p Q)

private theorem ec48090_3697_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_286 (ec48090_3697_1_605 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_286 (ec48090_3697_1_324 p) (ec48090_3697_1_605 p Q) (ec48090_3697_1_712 p Q)

private theorem ec48090_3697_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_283 (ec48090_3697_1_603 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_283 (ec48090_3697_1_22 p) (ec48090_3697_1_603 p Q) (ec48090_3697_1_716 p Q)

private theorem ec48090_3697_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_272 (ec48090_3697_1_601 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_272 (ec48090_3697_1_84 p) (ec48090_3697_1_601 p Q) (ec48090_3697_1_720 p Q)

private theorem ec48090_3697_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_272) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_272 (ec48090_3697_1_84 p) (ec48090_3697_1_601 p Q) (ec48090_3697_1_720 p Q)

private theorem ec48090_3697_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_25 ec48090_3697_1_350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_84 p) ec48090_3697_1_25) (Nat.add ec48090_3697_1_402 ec48090_3697_1_350) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_84 p) ec48090_3697_1_25 ec48090_3697_1_402 ec48090_3697_1_350 (ec48090_3697_1_729 p Q)

private theorem ec48090_3697_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_268 (ec48090_3697_1_599 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_268 (ec48090_3697_1_173 p) (ec48090_3697_1_599 p Q) (ec48090_3697_1_728 p Q)

private theorem ec48090_3697_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_266 (ec48090_3697_1_597 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_266 (ec48090_3697_1_195 p) (ec48090_3697_1_597 p Q) (ec48090_3697_1_733 p Q)

private theorem ec48090_3697_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_264 (ec48090_3697_1_595 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_264 (ec48090_3697_1_366 p) (ec48090_3697_1_595 p Q) (ec48090_3697_1_738 p Q)

private theorem ec48090_3697_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_257 (ec48090_3697_1_594 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_257 (ec48090_3697_1_168 p) (ec48090_3697_1_594 p Q) (ec48090_3697_1_745 p Q)

private theorem ec48090_3697_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_253 (ec48090_3697_1_593 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_253 (ec48090_3697_1_87 p) (ec48090_3697_1_593 p Q) (ec48090_3697_1_751 p Q)

private theorem ec48090_3697_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_251 (ec48090_3697_1_591 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_251 ec48090_3697_1_26 (ec48090_3697_1_591 p Q) (ec48090_3697_1_756 p Q)

private theorem ec48090_3697_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) (Nat.add ec48090_3697_1_423 ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_708 p Q (ec48090_3697_1_688 p Q)

private theorem ec48090_3697_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_247 (ec48090_3697_1_587 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_247 ec48090_3697_1_23 (ec48090_3697_1_587 p Q) (ec48090_3697_1_764 p Q)

private theorem ec48090_3697_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_244 (ec48090_3697_1_585 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_244 (ec48090_3697_1_208 p) (ec48090_3697_1_585 p Q) (ec48090_3697_1_771 p Q)

private theorem ec48090_3697_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_232 (ec48090_3697_1_584 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_232 ec48090_3697_1_24 (ec48090_3697_1_584 p Q) (ec48090_3697_1_776 p Q)

private theorem ec48090_3697_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_227 (ec48090_3697_1_579 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_227 (ec48090_3697_1_306 p Q) (ec48090_3697_1_579 p Q) (ec48090_3697_1_780 p Q)

private theorem ec48090_3697_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_221 (ec48090_3697_1_577 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_221 ec48090_3697_1_21 (ec48090_3697_1_577 p Q) (ec48090_3697_1_783 p Q)

private theorem ec48090_3697_1_797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_211 (ec48090_3697_1_568 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_211 (ec48090_3697_1_403 p) (ec48090_3697_1_568 p Q) (ec48090_3697_1_787 p Q)

private theorem ec48090_3697_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_200 (ec48090_3697_1_556 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_200 (ec48090_3697_1_462 p Q) (ec48090_3697_1_556 p Q) (ec48090_3697_1_797 p Q)

private theorem ec48090_3697_1_810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_193 (ec48090_3697_1_547 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_193 (ec48090_3697_1_254 Q) (ec48090_3697_1_547 p Q) (ec48090_3697_1_804 p Q)

private theorem ec48090_3697_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_183 (ec48090_3697_1_530 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_183 (ec48090_3697_1_242 p) (ec48090_3697_1_530 p Q) (ec48090_3697_1_810 p Q)

private theorem ec48090_3697_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_172 (ec48090_3697_1_513 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_172 (ec48090_3697_1_243 p) (ec48090_3697_1_513 p Q) (ec48090_3697_1_817 p Q)

private theorem ec48090_3697_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_165 (ec48090_3697_1_452 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_165 (ec48090_3697_1_339 p Q) (ec48090_3697_1_452 p) (ec48090_3697_1_823 p Q)

private theorem ec48090_3697_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_153 (ec48090_3697_1_433 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_153 (ec48090_3697_1_207 p) (ec48090_3697_1_433 p) (ec48090_3697_1_826 p Q)

private theorem ec48090_3697_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_142 (ec48090_3697_1_397 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_142 ec48090_3697_1_131 (ec48090_3697_1_397 p) (ec48090_3697_1_829 p Q)

private theorem ec48090_3697_1_838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_119) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_119 ec48090_3697_1_25 (ec48090_3697_1_377 p) (ec48090_3697_1_834 p Q)

private theorem ec48090_3697_1_839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_119) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_119 ec48090_3697_1_25 (ec48090_3697_1_377 p) (ec48090_3697_1_834 p Q)

private theorem ec48090_3697_1_840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_119 (ec48090_3697_1_377 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_119 ec48090_3697_1_25 (ec48090_3697_1_377 p) (ec48090_3697_1_834 p Q)

private theorem ec48090_3697_1_845 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_196 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_86 (ec48090_3697_1_196 p) (ec48090_3697_1_331 p) (ec48090_3697_1_840 p Q)

private theorem ec48090_3697_1_848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_55 ec48090_3697_1_423 → @Eq Real ec48090_3697_1_25 ec48090_3697_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_349 ec48090_3697_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q ec48090_3697_1_25 ec48090_3697_1_55 ec48090_3697_1_349 ec48090_3697_1_423 (ec48090_3697_1_839 p Q)

private theorem ec48090_3697_1_852 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_91 p ec48090_3697_1_25) ec48090_3697_1_471 → @Eq Real (ec48090_3697_1_196 p) (ec48090_3697_1_91 p ec48090_3697_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_346 ec48090_3697_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_196 p) (ec48090_3697_1_91 p ec48090_3697_1_25) ec48090_3697_1_346 ec48090_3697_1_471 (ec48090_3697_1_845 p Q)

private theorem ec48090_3697_1_880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_409 ec48090_3697_1_509) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_714 p Q (ec48090_3697_1_769 p Q)

private theorem ec48090_3697_1_881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_409 ec48090_3697_1_509) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_880 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3697_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_25 ec48090_3697_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_349 ec48090_3697_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_848 p Q (ec48090_3697_1_701 p Q)

private theorem ec48090_3697_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_349 ec48090_3697_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_891 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec48090_3697_1_916 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_84 p) ec48090_3697_1_25) (Nat.add ec48090_3697_1_402 ec48090_3697_1_350) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_731 p Q (ec48090_3697_1_838 p Q)

private theorem ec48090_3697_1_968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_196 p) (ec48090_3697_1_91 p ec48090_3697_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_346 ec48090_3697_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_852 p Q (ec48090_3697_1_916 p Q)

private theorem ec48090_3697_1_969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_346 ec48090_3697_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_968 p Q ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3697_1_190 p) (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 1) (ec48090_3697_1_203 p) ((by decide +kernel))).1 (ec48090_3697_1_588 p))

private theorem ec48090_3878_1_9 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec48090_3878_1_13 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_3878_1_9 p).2

private theorem ec48090_3878_1_36 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_25 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48090_3878_1_25 p)

private theorem ec48090_3878_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec48090_3878_1_24) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec48090_3878_1_24 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_3878_1_24

private theorem ec48090_3878_1_67 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec48090_3878_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_3878_1_32)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec48090_3878_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_3878_1_32

private theorem ec48090_3878_1_77 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_29 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3878_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3878_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_29 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_29 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3878_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3878_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_29 p) → @LE.le Real Real.instLE (ec48090_3878_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec48090_3878_1_90 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3878_1_27) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3878_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1

private theorem ec48090_3878_1_91 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec48090_3878_1_24) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec48090_3878_1_24 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec48090_3878_1_101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3878_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_3878_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3878_1_27) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3878_1_27 ((by decide +kernel))).2.2

private theorem ec48090_3878_1_106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3878_1_25 p) ec48090_3878_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3878_1_25 p) ec48090_3878_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_3878_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_25 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LE.le Real Real.instLE (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3878_1_25 p) ec48090_3878_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_3878_1_25 p) ec48090_3878_1_32 ((by decide +kernel))).2

private theorem ec48090_3878_1_111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_108 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_108 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48090_3878_1_108 p)

private theorem ec48090_3878_1_121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_116 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_116 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48090_3878_1_116 p)

private theorem ec48090_3878_1_132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3878_1_65 (ec48090_3878_1_29 p)) (ec48090_3878_1_29 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3878_1_65 (ec48090_3878_1_29 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_3878_1_27)

private theorem ec48090_3878_1_138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3878_1_103 p) ec48090_3878_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3878_1_103 p) ec48090_3878_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_3878_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_103 p) → @LE.le Real Real.instLE (ec48090_3878_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3878_1_103 p) ec48090_3878_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_3878_1_103 p) ec48090_3878_1_31 ((by decide +kernel))).2

private theorem ec48090_3878_1_140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec48090_3878_1_119 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec48090_3878_1_119 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec48090_3878_1_9 p).1

private theorem ec48090_3878_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_123 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LT.lt Real Real.instLT (ec48090_3878_1_123 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_123 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48090_3878_1_123 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_123 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LE.le Real Real.instLE (ec48090_3878_1_123 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_123 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3878_1_123 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_25 p) → @LE.le Real Real.instLE (ec48090_3878_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_123 p) → @LE.le Real Real.instLE (ec48090_3878_1_123 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_25 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_123 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_25 p) (ec48090_3878_1_123 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_25 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_123 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3878_1_25 p) (ec48090_3878_1_123 p)

private theorem ec48090_3878_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3878_1_117 (ec48090_3878_1_34 p)) (ec48090_3878_1_34 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3878_1_117 (ec48090_3878_1_34 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec48090_3878_1_150 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137

private theorem ec48090_3878_1_153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137

private theorem ec48090_3878_1_154 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137 ec48090_3878_1_35 ec48090_3878_1_137 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137

private theorem ec48090_3878_1_172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_30 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p)

private theorem ec48090_3878_1_173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_30 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p)

private theorem ec48090_3878_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p) ec48090_3878_1_30 (ec48090_3878_1_166 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p)

private theorem ec48090_3878_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_26 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)

private theorem ec48090_3878_1_186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) ec48090_3878_1_26 (ec48090_3878_1_178 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)

private theorem ec48090_3878_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_26 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)

private theorem ec48090_3878_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3878_1_185 p)

private theorem ec48090_3878_1_189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_185 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3878_1_185 p)

private theorem ec48090_3878_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec48090_3878_1_184 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_184 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_184 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3878_1_184 p))) (And (@LT.lt Real Real.instLT (ec48090_3878_1_184 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec48090_3878_1_184 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_184 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3878_1_184 p))) (@LE.le Real Real.instLE (ec48090_3878_1_184 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec48090_3878_1_184 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec48090_3878_1_184 p)

private theorem ec48090_3878_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_185 p) ec48090_3878_1_74 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_185 p) (Nat.mul (Nat.succ n) ec48090_3878_1_74) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3878_1_185 p) ec48090_3878_1_74

private theorem ec48090_3878_1_208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec48090_3878_1_203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_203 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_203 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3878_1_203 p))) (And (@LT.lt Real Real.instLT (ec48090_3878_1_203 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec48090_3878_1_203 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_203 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3878_1_203 p))) (@LE.le Real Real.instLE (ec48090_3878_1_203 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec48090_3878_1_203 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec48090_3878_1_203 p)

private theorem ec48090_3878_1_230 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137 ec48090_3878_1_5 ec48090_3878_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137 ec48090_3878_1_5 ec48090_3878_1_66 ec48090_3878_1_93 ec48090_3878_1_154

private theorem ec48090_3878_1_233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_185 p) ec48090_3878_1_100 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_185 p) ec48090_3878_1_120 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_185 p) (Nat.add ec48090_3878_1_100 ec48090_3878_1_120) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3878_1_185 p) ec48090_3878_1_100 ec48090_3878_1_120

private theorem ec48090_3878_1_246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3878_1_113 (ec48090_3878_1_214 p)) (ec48090_3878_1_214 p) Bool.false (nat_lit 20) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3878_1_113 (ec48090_3878_1_214 p) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))

private theorem ec48090_3878_1_251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_248 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_248 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48090_3878_1_248 p)

private theorem ec48090_3878_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p) ec48090_3878_1_8 (ec48090_3878_1_87 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p) ec48090_3878_1_8 (ec48090_3878_1_123 p) (ec48090_3878_1_87 p) (ec48090_3878_1_175 p)

private theorem ec48090_3878_1_292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3878_1_116 p) → @LE.le Real Real.instLE (ec48090_3878_1_116 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_245 p) (ec48090_3878_1_116 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_245 p) (ec48090_3878_1_116 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_245 p) (ec48090_3878_1_116 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_245 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_116 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_245 p) (ec48090_3878_1_116 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_245 p) (ec48090_3878_1_116 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_245 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3878_1_116 p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3878_1_245 p) (ec48090_3878_1_116 p)).2.2.2.2.2.2.2.2.2

private theorem ec48090_3878_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_151 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_26 ec48090_3878_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_187 p ec48090_3878_1_3 (ec48090_3878_1_151 p) (ec48090_3878_1_89 p) (ec48090_3878_1_186 p)

private theorem ec48090_3878_1_313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) ec48090_3878_1_3 (ec48090_3878_1_89 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) ec48090_3878_1_3 (ec48090_3878_1_151 p) (ec48090_3878_1_89 p) (ec48090_3878_1_186 p)

private theorem ec48090_3878_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec48090_3878_1_206 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec48090_3878_1_193 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3878_1_206 p) (ec48090_3878_1_193 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3878_1_40 (ec48090_3878_1_193 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec48090_3878_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p)) (ec48090_3878_1_34 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_26 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_183 p (nat_lit 1) (ec48090_3878_1_34 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_3878_1_313 p)

private theorem ec48090_3878_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p) ec48090_3878_1_33 (ec48090_3878_1_357 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p)

private theorem ec48090_3878_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p)

private theorem ec48090_3878_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p)

private theorem ec48090_3878_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_185 p) (Nat.add ec48090_3878_1_79 ec48090_3878_1_76) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3878_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec48090_3878_1_34 p)) (ec48090_3878_1_151 p) ec48090_3878_1_79 ec48090_3878_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3878_1_185 p) (ec48090_3878_1_34 p) ec48090_3878_1_54 (nat_lit 1000) (ec48090_3878_1_187 p (nat_lit 1) (ec48090_3878_1_34 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_3878_1_313 p))) (ec48090_3878_1_183 p ec48090_3878_1_3 (ec48090_3878_1_151 p) (ec48090_3878_1_89 p) (ec48090_3878_1_186 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3878_1_151 p) (ec48090_3878_1_34 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec48090_3878_1_149 p))

private theorem ec48090_3878_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p) ec48090_3878_1_10 (ec48090_3878_1_259 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p) ec48090_3878_1_10 (ec48090_3878_1_293 p) (ec48090_3878_1_259 p) (ec48090_3878_1_365 p)

private theorem ec48090_3878_1_432 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3878_1_66 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec48090_3878_1_35 ec48090_3878_1_137 (Nat.add ec48090_3878_1_97 ec48090_3878_1_115) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3878_1_66 (nat_lit 0) (ec48090_3878_1_37 ec48090_3878_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48090_3878_1_155) (ec48090_3878_1_150 ec48090_3878_1_5 ec48090_3878_1_66 ec48090_3878_1_93 ec48090_3878_1_154) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48090_3878_1_155 ec48090_3878_1_97 ec48090_3878_1_115 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48090_3878_1_155 ec48090_3878_1_72 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48090_3878_1_155 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3878_1_40 (nat_lit 0) ec48090_3878_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48090_3878_1_155) (ec48090_3878_1_153 (nat_lit 1) ec48090_3878_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_3878_1_230) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48090_3878_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec48090_3878_1_40) ec48090_3878_1_66 ec48090_3878_1_71 ec48090_3878_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48090_3878_1_155 ec48090_3878_1_40 ec48090_3878_1_53 (nat_lit 1000000) (ec48090_3878_1_150 (nat_lit 1) ec48090_3878_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_3878_1_230)) (ec48090_3878_1_153 ec48090_3878_1_5 ec48090_3878_1_66 ec48090_3878_1_93 ec48090_3878_1_154) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_3878_1_66 ec48090_3878_1_40 Bool.false (nat_lit 1000000) (nat_lit 0) ec48090_3878_1_41)))

private theorem ec48090_3878_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_34 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3878_1_66 (ec48090_3878_1_34 p) ec48090_3878_1_432 (ec48090_3878_1_91 p)

private theorem ec48090_3878_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_25 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_34 p) (ec48090_3878_1_25 p) (ec48090_3878_1_434 p) (ec48090_3878_1_67 p)

private theorem ec48090_3878_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_128 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_130 p) (ec48090_3878_1_128 p) ((ec48090_3878_1_106 p).1 (ec48090_3878_1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48090_3878_1_128 p) (ec48090_3878_1_130 p) (ec48090_3878_1_69 p))

private theorem ec48090_3878_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_29 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_128 p) (ec48090_3878_1_29 p) (ec48090_3878_1_440 p) (ec48090_3878_1_140 p)

private theorem ec48090_3878_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_201 (ec48090_3878_1_458 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)

private theorem ec48090_3878_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 861092624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 861092624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 861092624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)

private theorem ec48090_3878_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 861092624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 861092624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 861092624) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)

private theorem ec48090_3878_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 861092624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 861092624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 861092624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)

private theorem ec48090_3878_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3878_1_462 p)

private theorem ec48090_3878_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_15) ec48090_3878_1_275 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3878_1_15)) (Nat.mul n ec48090_3878_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_465 p ec48090_3878_1_15 ec48090_3878_1_275

private theorem ec48090_3878_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_15 ec48090_3878_1_274 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3878_1_15) (Nat.mul n ec48090_3878_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_467 p ec48090_3878_1_15 ec48090_3878_1_274

private theorem ec48090_3878_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_17) ec48090_3878_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3878_1_17)) (Nat.mul n ec48090_3878_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_465 p ec48090_3878_1_17 ec48090_3878_1_277

private theorem ec48090_3878_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_200 (ec48090_3878_1_457 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_200 (ec48090_3878_1_129 p) (ec48090_3878_1_457 p) (ec48090_3878_1_459 p)

private theorem ec48090_3878_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_198 (ec48090_3878_1_456 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_198 (ec48090_3878_1_164 p) (ec48090_3878_1_456 p) (ec48090_3878_1_481 p)

private theorem ec48090_3878_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_198 (ec48090_3878_1_164 p) (ec48090_3878_1_456 p) (ec48090_3878_1_481 p)

private theorem ec48090_3878_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_198 (ec48090_3878_1_164 p) (ec48090_3878_1_456 p) (ec48090_3878_1_481 p)

private theorem ec48090_3878_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_479 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_480 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_479 ec48090_3878_1_480) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_479 ec48090_3878_1_480

private theorem ec48090_3878_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (Nat.add ec48090_3878_1_479 ec48090_3878_1_480) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 861092624) ec48090_3878_1_201 (Nat.add ec48090_3878_1_479 ec48090_3878_1_480)) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) (Nat.add ec48090_3878_1_479 ec48090_3878_1_480)

private theorem ec48090_3878_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_479 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_480 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_479 ec48090_3878_1_480) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_485 p Bool.true

private theorem ec48090_3878_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_479 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_480 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_479 ec48090_3878_1_480) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_487 p Bool.true

private theorem ec48090_3878_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_55 p) (ec48090_3878_1_129 p)) ec48090_3878_1_363 → @Eq Real (ec48090_3878_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_55 p) (ec48090_3878_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_304 ec48090_3878_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_55 p) (ec48090_3878_1_129 p)) ec48090_3878_1_304 ec48090_3878_1_363 (ec48090_3878_1_484 p)

private theorem ec48090_3878_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_197 (ec48090_3878_1_156 p) (ec48090_3878_1_454 p) (ec48090_3878_1_482 p)

private theorem ec48090_3878_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_197 (ec48090_3878_1_454 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_197 (ec48090_3878_1_156 p) (ec48090_3878_1_454 p) (ec48090_3878_1_482 p)

private theorem ec48090_3878_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_197 (ec48090_3878_1_156 p) (ec48090_3878_1_454 p) (ec48090_3878_1_482 p)

private theorem ec48090_3878_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_164 p) ec48090_3878_1_305 → @Eq Real (ec48090_3878_1_156 p) (ec48090_3878_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_302 ec48090_3878_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_156 p) (ec48090_3878_1_164 p) ec48090_3878_1_302 ec48090_3878_1_305 (ec48090_3878_1_490 p)

private theorem ec48090_3878_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_196 (ec48090_3878_1_453 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_196 ec48090_3878_1_23 (ec48090_3878_1_453 p) (ec48090_3878_1_491 p)

private theorem ec48090_3878_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_196) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_196 ec48090_3878_1_23 (ec48090_3878_1_453 p) (ec48090_3878_1_491 p)

private theorem ec48090_3878_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_196) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_196 ec48090_3878_1_23 (ec48090_3878_1_453 p) (ec48090_3878_1_491 p)

private theorem ec48090_3878_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_48 ec48090_3878_1_17) ec48090_3878_1_361 → @Eq Real ec48090_3878_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_48 ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_301 ec48090_3878_1_361) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p ec48090_3878_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_48 ec48090_3878_1_17) ec48090_3878_1_301 ec48090_3878_1_361 (ec48090_3878_1_495 p)

private theorem ec48090_3878_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_194 (ec48090_3878_1_452 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_194 (ec48090_3878_1_60 p) (ec48090_3878_1_452 p) (ec48090_3878_1_494 p)

private theorem ec48090_3878_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_194) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_194 (ec48090_3878_1_60 p) (ec48090_3878_1_452 p) (ec48090_3878_1_494 p)

private theorem ec48090_3878_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_60 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_194) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_194 (ec48090_3878_1_60 p) (ec48090_3878_1_452 p) (ec48090_3878_1_494 p)

private theorem ec48090_3878_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_14) ec48090_3878_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_60 p) ec48090_3878_1_14)) (Nat.add ec48090_3878_1_297 ec48090_3878_1_228) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_466 p (ec48090_3878_1_60 p) ec48090_3878_1_14 ec48090_3878_1_297 ec48090_3878_1_228 (ec48090_3878_1_500 p)

private theorem ec48090_3878_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_55 p) ec48090_3878_1_257 → @LE.le Real Real.instLE (ec48090_3878_1_60 p) (ec48090_3878_1_55 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_297 ec48090_3878_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_471 p (ec48090_3878_1_60 p) (ec48090_3878_1_55 p) ec48090_3878_1_297 ec48090_3878_1_257 (ec48090_3878_1_500 p)

private theorem ec48090_3878_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_23 ec48090_3878_1_300 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_60 p) ec48090_3878_1_23) (Nat.add ec48090_3878_1_298 ec48090_3878_1_300) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p (ec48090_3878_1_60 p) ec48090_3878_1_23 ec48090_3878_1_298 ec48090_3878_1_300 (ec48090_3878_1_499 p)

private theorem ec48090_3878_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_145 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_191 (ec48090_3878_1_145 p) (ec48090_3878_1_450 p) (ec48090_3878_1_498 p)

private theorem ec48090_3878_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_191 (ec48090_3878_1_145 p) (ec48090_3878_1_450 p) (ec48090_3878_1_498 p)

private theorem ec48090_3878_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_191 (ec48090_3878_1_450 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_191 (ec48090_3878_1_145 p) (ec48090_3878_1_450 p) (ec48090_3878_1_498 p)

private theorem ec48090_3878_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_156 p) (ec48090_3878_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_302 ec48090_3878_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_493 p (ec48090_3878_1_483 p)

private theorem ec48090_3878_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_302 ec48090_3878_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_507 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3878_1_147 p) (ec48090_3878_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec48090_3878_1_25 p) (ec48090_3878_1_108 p) (ec48090_3878_1_123 p) (ec48090_3878_1_147 p) (ec48090_3878_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48090_3878_1_98 p (ec48090_3878_1_108 p)) (ec48090_3878_1_147 p) (ec48090_3878_1_171 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48090_3878_1_25 p) (ec48090_3878_1_108 p) (ec48090_3878_1_110 p) (ec48090_3878_1_148 p) (ec48090_3878_1_171 p) (ec48090_3878_1_36 p) (ec48090_3878_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec48090_3878_1_25 p) ec48090_3878_1_40 (ec48090_3878_1_148 p) (ec48090_3878_1_148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48090_3878_1_148 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48090_3878_1_108 p) (ec48090_3878_1_25 p) (ec48090_3878_1_148 p) (ec48090_3878_1_110 p) (ec48090_3878_1_171 p) (ec48090_3878_1_111 p) (ec48090_3878_1_36 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec48090_3878_1_25 p) (ec48090_3878_1_148 p) ec48090_3878_1_40 (ec48090_3878_1_148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48090_3878_1_148 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec48090_3878_1_160 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec48090_3878_1_27 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))

private theorem ec48090_3878_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_156 p) ec48090_3878_1_303 → @Eq Real (ec48090_3878_1_145 p) (ec48090_3878_1_156 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_294 ec48090_3878_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_145 p) (ec48090_3878_1_156 p) ec48090_3878_1_294 ec48090_3878_1_303 (ec48090_3878_1_504 p)

private theorem ec48090_3878_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_182) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_182 (ec48090_3878_1_131 p) (ec48090_3878_1_448 p) (ec48090_3878_1_506 p)

private theorem ec48090_3878_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_182) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_182 (ec48090_3878_1_131 p) (ec48090_3878_1_448 p) (ec48090_3878_1_506 p)

private theorem ec48090_3878_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_182 (ec48090_3878_1_448 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_182 (ec48090_3878_1_131 p) (ec48090_3878_1_448 p) (ec48090_3878_1_506 p)

private theorem ec48090_3878_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_375) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_375 Bool.false (nat_lit 127) (ec48090_3878_1_508 p)

private theorem ec48090_3878_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_145 p) ec48090_3878_1_295 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_131 p) (ec48090_3878_1_145 p)) (Nat.add ec48090_3878_1_291 ec48090_3878_1_295) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p (ec48090_3878_1_131 p) (ec48090_3878_1_145 p) ec48090_3878_1_291 ec48090_3878_1_295 (ec48090_3878_1_510 p)

private theorem ec48090_3878_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_64 p ec48090_3878_1_23) ec48090_3878_1_373 → @Eq Real (ec48090_3878_1_131 p) (ec48090_3878_1_64 p ec48090_3878_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_290 ec48090_3878_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_131 p) (ec48090_3878_1_64 p ec48090_3878_1_23) ec48090_3878_1_290 ec48090_3878_1_373 (ec48090_3878_1_511 p)

private theorem ec48090_3878_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_376 ec48090_3878_1_330) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_376 ec48090_3878_1_330 Bool.false Bool.false (ec48090_3878_1_513 p)

private theorem ec48090_3878_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_181 (ec48090_3878_1_447 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_181 (ec48090_3878_1_192 p) (ec48090_3878_1_447 p) (ec48090_3878_1_512 p)

private theorem ec48090_3878_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_192 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_181) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_181 (ec48090_3878_1_192 p) (ec48090_3878_1_447 p) (ec48090_3878_1_512 p)

private theorem ec48090_3878_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_192 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_181) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_181 (ec48090_3878_1_192 p) (ec48090_3878_1_447 p) (ec48090_3878_1_512 p)

private theorem ec48090_3878_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_192 p))) ec48090_3878_1_288 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec48090_3878_1_462 p) (ec48090_3878_1_192 p) ec48090_3878_1_288 (ec48090_3878_1_519 p)

private theorem ec48090_3878_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_131 p) (ec48090_3878_1_145 p)) ec48090_3878_1_371 → @Eq Real (ec48090_3878_1_192 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_131 p) (ec48090_3878_1_145 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_289 ec48090_3878_1_371) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_192 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_131 p) (ec48090_3878_1_145 p)) ec48090_3878_1_289 ec48090_3878_1_371 (ec48090_3878_1_518 p)

private theorem ec48090_3878_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_180 (ec48090_3878_1_195 p) (ec48090_3878_1_445 p) (ec48090_3878_1_517 p)

private theorem ec48090_3878_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_180 (ec48090_3878_1_445 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_180 (ec48090_3878_1_195 p) (ec48090_3878_1_445 p) (ec48090_3878_1_517 p)

private theorem ec48090_3878_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_195 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_180 (ec48090_3878_1_195 p) (ec48090_3878_1_445 p) (ec48090_3878_1_517 p)

private theorem ec48090_3878_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_195 p) ec48090_3878_1_282 → @Eq Real (ec48090_3878_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_192 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_288 ec48090_3878_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_192 p)) (ec48090_3878_1_195 p) ec48090_3878_1_288 ec48090_3878_1_282 (ec48090_3878_1_520 p)

private theorem ec48090_3878_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_210 p) ec48090_3878_1_272 → @Eq Real (ec48090_3878_1_210 p) (ec48090_3878_1_195 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_285 ec48090_3878_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (ec48090_3878_1_195 p) (ec48090_3878_1_210 p) ec48090_3878_1_285 ec48090_3878_1_272 (ec48090_3878_1_524 p)

private theorem ec48090_3878_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_179) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_179 ec48090_3878_1_17 (ec48090_3878_1_444 p) (ec48090_3878_1_523 p)

private theorem ec48090_3878_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_179) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_179 ec48090_3878_1_17 (ec48090_3878_1_444 p) (ec48090_3878_1_523 p)

private theorem ec48090_3878_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_179 (ec48090_3878_1_444 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_179 ec48090_3878_1_17 (ec48090_3878_1_444 p) (ec48090_3878_1_523 p)

private theorem ec48090_3878_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3878_1_17)) (Nat.mul (nat_lit 3) ec48090_3878_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_476 p (nat_lit 3) (ec48090_3878_1_527 p)

private theorem ec48090_3878_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3878_1_17)) (Nat.mul (nat_lit 6) ec48090_3878_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_476 p (nat_lit 6) (ec48090_3878_1_527 p)

private theorem ec48090_3878_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3878_1_17) (Nat.mul (nat_lit 256) ec48090_3878_1_281) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_467 p ec48090_3878_1_17 ec48090_3878_1_281 (nat_lit 256) (ec48090_3878_1_528 p)

private theorem ec48090_3878_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_145 p) (ec48090_3878_1_156 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_294 ec48090_3878_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_509 p (ec48090_3878_1_492 p)

private theorem ec48090_3878_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_294 ec48090_3878_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_533 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3878_1_142 p) (ec48090_3878_1_147 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec48090_3878_1_104 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))

private theorem ec48090_3878_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_60 p) ec48090_3878_1_23) (Nat.add ec48090_3878_1_298 ec48090_3878_1_300) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_503 p (ec48090_3878_1_496 p)

private theorem ec48090_3878_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_177 (ec48090_3878_1_442 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_177 ec48090_3878_1_15 (ec48090_3878_1_442 p) (ec48090_3878_1_529 p)

private theorem ec48090_3878_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_177 ec48090_3878_1_15 (ec48090_3878_1_442 p) (ec48090_3878_1_529 p)

private theorem ec48090_3878_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_177 ec48090_3878_1_15 (ec48090_3878_1_442 p) (ec48090_3878_1_529 p)

private theorem ec48090_3878_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_20 ec48090_3878_1_231 → @Eq Real ec48090_3878_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_286 ec48090_3878_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3878_1_17) ec48090_3878_1_20 ec48090_3878_1_286 ec48090_3878_1_231 (ec48090_3878_1_531 p)

private theorem ec48090_3878_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_21 ec48090_3878_1_234 → @Eq Real ec48090_3878_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_287 ec48090_3878_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3878_1_17) ec48090_3878_1_21 ec48090_3878_1_287 ec48090_3878_1_234 (ec48090_3878_1_530 p)

private theorem ec48090_3878_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_372) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_372 Bool.false (nat_lit 127) (ec48090_3878_1_534 p)

private theorem ec48090_3878_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3878_1_15)) (Nat.mul (nat_lit 3) ec48090_3878_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_474 p (nat_lit 3) (ec48090_3878_1_537 p)

private theorem ec48090_3878_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3878_1_15)) (Nat.mul (nat_lit 6) ec48090_3878_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_474 p (nat_lit 6) (ec48090_3878_1_537 p)

private theorem ec48090_3878_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_3878_1_15) (Nat.mul (nat_lit 1) ec48090_3878_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_475 p (nat_lit 1) (ec48090_3878_1_538 p)

private theorem ec48090_3878_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48090_3878_1_15) (Nat.mul (nat_lit 2) ec48090_3878_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_475 p (nat_lit 2) (ec48090_3878_1_538 p)

private theorem ec48090_3878_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_210 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_176 (ec48090_3878_1_210 p) (ec48090_3878_1_439 p) (ec48090_3878_1_536 p)

private theorem ec48090_3878_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_176 (ec48090_3878_1_439 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_176 (ec48090_3878_1_210 p) (ec48090_3878_1_439 p) (ec48090_3878_1_536 p)

private theorem ec48090_3878_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_210 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_176 (ec48090_3878_1_210 p) (ec48090_3878_1_439 p) (ec48090_3878_1_536 p)

private theorem ec48090_3878_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_20) ec48090_3878_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_42 ec48090_3878_1_20)) (Nat.add ec48090_3878_1_278 ec48090_3878_1_232) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_466 p ec48090_3878_1_42 ec48090_3878_1_20 ec48090_3878_1_278 ec48090_3878_1_232 (ec48090_3878_1_543 p)

private theorem ec48090_3878_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_21) ec48090_3878_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_43 ec48090_3878_1_21)) (Nat.add ec48090_3878_1_279 ec48090_3878_1_235) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_466 p ec48090_3878_1_43 ec48090_3878_1_21 ec48090_3878_1_279 ec48090_3878_1_235 (ec48090_3878_1_542 p)

private theorem ec48090_3878_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_17 ec48090_3878_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_38 ec48090_3878_1_17) (Nat.add ec48090_3878_1_280 ec48090_3878_1_281) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p ec48090_3878_1_38 ec48090_3878_1_17 ec48090_3878_1_280 ec48090_3878_1_281 (ec48090_3878_1_545 p)

private theorem ec48090_3878_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_17 ec48090_3878_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_48 ec48090_3878_1_17) (Nat.add ec48090_3878_1_276 ec48090_3878_1_281) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p ec48090_3878_1_48 ec48090_3878_1_17 ec48090_3878_1_276 ec48090_3878_1_281 (ec48090_3878_1_544 p)

private theorem ec48090_3878_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_170) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_170 ec48090_3878_1_16 (ec48090_3878_1_437 p) (ec48090_3878_1_547 p)

private theorem ec48090_3878_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_170) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_170 ec48090_3878_1_16 (ec48090_3878_1_437 p) (ec48090_3878_1_547 p)

private theorem ec48090_3878_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_170 (ec48090_3878_1_437 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_170 ec48090_3878_1_16 (ec48090_3878_1_437 p) (ec48090_3878_1_547 p)

private theorem ec48090_3878_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_38 ec48090_3878_1_17) ec48090_3878_1_360 → @Eq Real ec48090_3878_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_38 ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_269 ec48090_3878_1_360) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p ec48090_3878_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_38 ec48090_3878_1_17) ec48090_3878_1_269 ec48090_3878_1_360 (ec48090_3878_1_553 p)

private theorem ec48090_3878_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_169 (ec48090_3878_1_431 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_169 (ec48090_3878_1_216 p) (ec48090_3878_1_431 p) (ec48090_3878_1_555 p)

private theorem ec48090_3878_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_216 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_169 (ec48090_3878_1_216 p) (ec48090_3878_1_431 p) (ec48090_3878_1_555 p)

private theorem ec48090_3878_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_216 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_169 (ec48090_3878_1_216 p) (ec48090_3878_1_431 p) (ec48090_3878_1_555 p)

private theorem ec48090_3878_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_16 ec48090_3878_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_216 p) ec48090_3878_1_16) (Nat.add ec48090_3878_1_267 ec48090_3878_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p (ec48090_3878_1_216 p) ec48090_3878_1_16 ec48090_3878_1_267 ec48090_3878_1_270 (ec48090_3878_1_559 p)

private theorem ec48090_3878_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_210 p)) ec48090_3878_1_273 → @Eq Real (ec48090_3878_1_216 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_210 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_268 ec48090_3878_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_216 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_210 p)) ec48090_3878_1_268 ec48090_3878_1_273 (ec48090_3878_1_558 p)

private theorem ec48090_3878_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_22 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_167) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_167 (ec48090_3878_1_22 p) (ec48090_3878_1_427 p) (ec48090_3878_1_557 p)

private theorem ec48090_3878_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_22 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_167) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_167 (ec48090_3878_1_22 p) (ec48090_3878_1_427 p) (ec48090_3878_1_557 p)

private theorem ec48090_3878_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_167 (ec48090_3878_1_427 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_167 (ec48090_3878_1_22 p) (ec48090_3878_1_427 p) (ec48090_3878_1_557 p)

private theorem ec48090_3878_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_131 p) (ec48090_3878_1_145 p)) (Nat.add ec48090_3878_1_291 ec48090_3878_1_295) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_514 p (ec48090_3878_1_505 p)

private theorem ec48090_3878_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3878_1_22 p)) (Nat.mul (nat_lit 4) ec48090_3878_1_265) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_467 p (ec48090_3878_1_22 p) ec48090_3878_1_265 (nat_lit 4) (ec48090_3878_1_563 p)

private theorem ec48090_3878_1_567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_165) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_165 (ec48090_3878_1_59 p) (ec48090_3878_1_425 p) (ec48090_3878_1_564 p)

private theorem ec48090_3878_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_165 (ec48090_3878_1_425 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_165 (ec48090_3878_1_59 p) (ec48090_3878_1_425 p) (ec48090_3878_1_564 p)

private theorem ec48090_3878_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_165) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_165 (ec48090_3878_1_59 p) (ec48090_3878_1_425 p) (ec48090_3878_1_564 p)

private theorem ec48090_3878_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_18 ec48090_3878_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_59 p) ec48090_3878_1_18) (Nat.add ec48090_3878_1_260 ec48090_3878_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p (ec48090_3878_1_59 p) ec48090_3878_1_18 ec48090_3878_1_260 ec48090_3878_1_212 (ec48090_3878_1_569 p)

private theorem ec48090_3878_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_22 p)) ec48090_3878_1_264 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_59 p) (ec48090_3878_1_22 p))) (Nat.add ec48090_3878_1_262 ec48090_3878_1_264) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_466 p (ec48090_3878_1_59 p) (ec48090_3878_1_22 p) ec48090_3878_1_262 ec48090_3878_1_264 (ec48090_3878_1_567 p)

private theorem ec48090_3878_1_572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_55 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_161) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_161 (ec48090_3878_1_55 p) (ec48090_3878_1_424 p) (ec48090_3878_1_568 p)

private theorem ec48090_3878_1_573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_161 (ec48090_3878_1_424 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_161 (ec48090_3878_1_55 p) (ec48090_3878_1_424 p) (ec48090_3878_1_568 p)

private theorem ec48090_3878_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_55 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_161) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_161 (ec48090_3878_1_55 p) (ec48090_3878_1_424 p) (ec48090_3878_1_568 p)

private theorem ec48090_3878_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3878_1_55 p))) (Nat.mul (nat_lit 500) ec48090_3878_1_256) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_465 p (ec48090_3878_1_55 p) ec48090_3878_1_256 (nat_lit 500) (ec48090_3878_1_574 p)

private theorem ec48090_3878_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_129 p) ec48090_3878_1_307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_55 p) (ec48090_3878_1_129 p)) (Nat.add ec48090_3878_1_257 ec48090_3878_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p (ec48090_3878_1_55 p) (ec48090_3878_1_129 p) ec48090_3878_1_257 ec48090_3878_1_307 (ec48090_3878_1_572 p)

private theorem ec48090_3878_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_152 (ec48090_3878_1_421 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_152 (ec48090_3878_1_135 p) (ec48090_3878_1_421 p) (ec48090_3878_1_573 p)

private theorem ec48090_3878_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_135 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_152) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_152 (ec48090_3878_1_135 p) (ec48090_3878_1_421 p) (ec48090_3878_1_573 p)

private theorem ec48090_3878_1_579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_152) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_152 (ec48090_3878_1_135 p) (ec48090_3878_1_421 p) (ec48090_3878_1_573 p)

private theorem ec48090_3878_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_135 p) ec48090_3878_1_255 → @Eq Real (ec48090_3878_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3878_1_55 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_261 ec48090_3878_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3878_1_55 p)) (ec48090_3878_1_135 p) ec48090_3878_1_261 ec48090_3878_1_255 (ec48090_3878_1_575 p)

private theorem ec48090_3878_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_134 p) ec48090_3878_1_219 → @Eq Real (ec48090_3878_1_134 p) (ec48090_3878_1_135 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_253 ec48090_3878_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (ec48090_3878_1_135 p) (ec48090_3878_1_134 p) ec48090_3878_1_253 ec48090_3878_1_219 (ec48090_3878_1_578 p)

private theorem ec48090_3878_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_126 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_146) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_146 (ec48090_3878_1_126 p) (ec48090_3878_1_419 p) (ec48090_3878_1_577 p)

private theorem ec48090_3878_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_146) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_146 (ec48090_3878_1_126 p) (ec48090_3878_1_419 p) (ec48090_3878_1_577 p)

private theorem ec48090_3878_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_146 (ec48090_3878_1_419 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_146 (ec48090_3878_1_126 p) (ec48090_3878_1_419 p) (ec48090_3878_1_577 p)

private theorem ec48090_3878_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3878_1_22 p)) ec48090_3878_1_266 → @Eq Real (ec48090_3878_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3878_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_250 ec48090_3878_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3878_1_22 p)) ec48090_3878_1_250 ec48090_3878_1_266 (ec48090_3878_1_582 p)

private theorem ec48090_3878_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_254 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_143) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_143 (ec48090_3878_1_254 p) (ec48090_3878_1_413 p) (ec48090_3878_1_584 p)

private theorem ec48090_3878_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_254 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_143) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_143 (ec48090_3878_1_254 p) (ec48090_3878_1_413 p) (ec48090_3878_1_584 p)

private theorem ec48090_3878_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_143 (ec48090_3878_1_413 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_143 (ec48090_3878_1_254 p) (ec48090_3878_1_413 p) (ec48090_3878_1_584 p)

private theorem ec48090_3878_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_55 p) (ec48090_3878_1_129 p)) (Nat.add ec48090_3878_1_257 ec48090_3878_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_576 p (ec48090_3878_1_460 p ec48090_3878_1_200 (ec48090_3878_1_129 p) (ec48090_3878_1_457 p) (ec48090_3878_1_459 p))

private theorem ec48090_3878_1_590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_126 p) ec48090_3878_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_254 p) (ec48090_3878_1_126 p)) (Nat.add ec48090_3878_1_243 ec48090_3878_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_469 p (ec48090_3878_1_254 p) (ec48090_3878_1_126 p) ec48090_3878_1_243 ec48090_3878_1_247 (ec48090_3878_1_586 p)

private theorem ec48090_3878_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_139 (ec48090_3878_1_393 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_139 (ec48090_3878_1_296 p) (ec48090_3878_1_393 p) (ec48090_3878_1_588 p)

private theorem ec48090_3878_1_592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_296 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_139 (ec48090_3878_1_296 p) (ec48090_3878_1_393 p) (ec48090_3878_1_588 p)

private theorem ec48090_3878_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_139 (ec48090_3878_1_296 p) (ec48090_3878_1_393 p) (ec48090_3878_1_588 p)

private theorem ec48090_3878_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_216 p) ec48090_3878_1_16) ec48090_3878_1_353 → @Eq Real (ec48090_3878_1_254 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_216 p) ec48090_3878_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_244 ec48090_3878_1_353) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_254 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_216 p) ec48090_3878_1_16) ec48090_3878_1_244 ec48090_3878_1_353 (ec48090_3878_1_587 p)

private theorem ec48090_3878_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_192 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_288 ec48090_3878_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_525 p (ec48090_3878_1_522 p)

private theorem ec48090_3878_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_288 ec48090_3878_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_595 p (ec48090_3878_1_190 p).1

private theorem ec48090_3878_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_131 p) (ec48090_3878_1_64 p ec48090_3878_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_290 ec48090_3878_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_515 p (ec48090_3878_1_535 p)

private theorem ec48090_3878_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_107 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_133) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_133 (ec48090_3878_1_107 p) (ec48090_3878_1_384 p) (ec48090_3878_1_591 p)

private theorem ec48090_3878_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_107 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_133) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_133 (ec48090_3878_1_107 p) (ec48090_3878_1_384 p) (ec48090_3878_1_591 p)

private theorem ec48090_3878_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_133 (ec48090_3878_1_384 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_133 (ec48090_3878_1_107 p) (ec48090_3878_1_384 p) (ec48090_3878_1_591 p)

private theorem ec48090_3878_1_601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_254 p) (ec48090_3878_1_126 p)) ec48090_3878_1_332 → @Eq Real (ec48090_3878_1_296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_254 p) (ec48090_3878_1_126 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_240 ec48090_3878_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_254 p) (ec48090_3878_1_126 p)) ec48090_3878_1_240 ec48090_3878_1_332 (ec48090_3878_1_592 p)

private theorem ec48090_3878_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_290 ec48090_3878_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_597 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3878_1_122 p) (ec48090_3878_1_34 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3878_1_70 (ec48090_3878_1_34 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))) ((by decide +kernel))).1 (ec48090_3878_1_434 p))

private theorem ec48090_3878_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_369 Bool.false (nat_lit 127) (ec48090_3878_1_596 p)

private theorem ec48090_3878_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_3878_1_107 p))) (Nat.mul (nat_lit 60) ec48090_3878_1_238) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_465 p (ec48090_3878_1_107 p) ec48090_3878_1_238 (nat_lit 60) (ec48090_3878_1_599 p)

private theorem ec48090_3878_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_127 (ec48090_3878_1_162 p) (ec48090_3878_1_368 p) (ec48090_3878_1_600 p)

private theorem ec48090_3878_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_127 (ec48090_3878_1_162 p) (ec48090_3878_1_368 p) (ec48090_3878_1_600 p)

private theorem ec48090_3878_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_127 (ec48090_3878_1_368 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_127 (ec48090_3878_1_162 p) (ec48090_3878_1_368 p) (ec48090_3878_1_600 p)

private theorem ec48090_3878_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_402) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_402 Bool.false (nat_lit 127) (ec48090_3878_1_602 p)

private theorem ec48090_3878_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_370 ec48090_3878_1_374) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_370 ec48090_3878_1_374 Bool.false Bool.false (ec48090_3878_1_603 p)

private theorem ec48090_3878_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_162 p) ec48090_3878_1_237 → @Eq Real (ec48090_3878_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_3878_1_107 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_241 ec48090_3878_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_3878_1_107 p)) (ec48090_3878_1_162 p) ec48090_3878_1_241 ec48090_3878_1_237 (ec48090_3878_1_604 p)

private theorem ec48090_3878_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_114 ec48090_3878_1_21 (ec48090_3878_1_352 p) (ec48090_3878_1_607 p)

private theorem ec48090_3878_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_114 (ec48090_3878_1_352 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_114 ec48090_3878_1_21 (ec48090_3878_1_352 p) (ec48090_3878_1_607 p)

private theorem ec48090_3878_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_114 ec48090_3878_1_21 (ec48090_3878_1_352 p) (ec48090_3878_1_607 p)

private theorem ec48090_3878_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_296 p) ec48090_3878_1_242 → @LT.lt Real Real.instLT (ec48090_3878_1_162 p) (ec48090_3878_1_296 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_236 ec48090_3878_1_242) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_473 p (ec48090_3878_1_162 p) (ec48090_3878_1_296 p) ec48090_3878_1_236 ec48090_3878_1_242 (ec48090_3878_1_606 p)

private theorem ec48090_3878_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_109 (ec48090_3878_1_328 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_109 ec48090_3878_1_20 (ec48090_3878_1_328 p) (ec48090_3878_1_612 p)

private theorem ec48090_3878_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_109 ec48090_3878_1_20 (ec48090_3878_1_328 p) (ec48090_3878_1_612 p)

private theorem ec48090_3878_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_109 ec48090_3878_1_20 (ec48090_3878_1_328 p) (ec48090_3878_1_612 p)

private theorem ec48090_3878_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_55 p) (ec48090_3878_1_129 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_304 ec48090_3878_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_489 p (ec48090_3878_1_589 p)

private theorem ec48090_3878_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_105 ec48090_3878_1_14 (ec48090_3878_1_316 p) (ec48090_3878_1_615 p)

private theorem ec48090_3878_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_105 ec48090_3878_1_14 (ec48090_3878_1_316 p) (ec48090_3878_1_615 p)

private theorem ec48090_3878_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_105 (ec48090_3878_1_316 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_105 ec48090_3878_1_14 (ec48090_3878_1_316 p) (ec48090_3878_1_615 p)

private theorem ec48090_3878_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_210 p) (ec48090_3878_1_195 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_285 ec48090_3878_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_526 p (ec48090_3878_1_548 p)

private theorem ec48090_3878_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_285 ec48090_3878_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_622 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3878_1_206 p) (ec48090_3878_1_193 p) (ec48090_3878_1_334 p))

private theorem ec48090_3878_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec48090_3878_1_60 p) (ec48090_3878_1_55 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_297 ec48090_3878_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_502 p (ec48090_3878_1_572 p)

private theorem ec48090_3878_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_304 ec48090_3878_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_618 p ((ec48090_3878_1_144 p).2.2.2.2.2.2.2.2.2.2.1 ((ec48090_3878_1_144 p).1 (ec48090_3878_1_435 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec48090_3878_1_30 (ec48090_3878_1_166 p) (Nat.add ec48090_3878_1_96 ec48090_3878_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_123 p) (nat_lit 0) (ec48090_3878_1_39 ec48090_3878_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3878_1_174 p)) (ec48090_3878_1_173 p ec48090_3878_1_8 (ec48090_3878_1_123 p) (ec48090_3878_1_87 p) (ec48090_3878_1_175 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3878_1_174 p) ec48090_3878_1_96 ec48090_3878_1_112 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3878_1_174 p) ec48090_3878_1_78 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3878_1_174 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_29 p) (nat_lit 0) ec48090_3878_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3878_1_174 p)) (ec48090_3878_1_172 p (nat_lit 1) (ec48090_3878_1_29 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec48090_3878_1_284 p)) (ec48090_3878_1_441 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3878_1_174 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3878_1_29 p)) (ec48090_3878_1_123 p) ec48090_3878_1_84 ec48090_3878_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3878_1_174 p) (ec48090_3878_1_29 p) ec48090_3878_1_56 (nat_lit 4) (ec48090_3878_1_173 p (nat_lit 1) (ec48090_3878_1_29 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec48090_3878_1_284 p))) (ec48090_3878_1_172 p ec48090_3878_1_8 (ec48090_3878_1_123 p) (ec48090_3878_1_87 p) (ec48090_3878_1_175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3878_1_123 p) (ec48090_3878_1_29 p) Bool.false (nat_lit 4) (nat_lit 0) (ec48090_3878_1_132 p)))))))

private theorem ec48090_3878_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_102 ec48090_3878_1_19 (ec48090_3878_1_310 p) (ec48090_3878_1_621 p)

private theorem ec48090_3878_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_102 ec48090_3878_1_19 (ec48090_3878_1_310 p) (ec48090_3878_1_621 p)

private theorem ec48090_3878_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_102 (ec48090_3878_1_310 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_102 ec48090_3878_1_19 (ec48090_3878_1_310 p) (ec48090_3878_1_621 p)

private theorem ec48090_3878_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_297 ec48090_3878_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_624 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_3878_1_34 p) (ec48090_3878_1_25 p) (ec48090_3878_1_67 p) (ec48090_3878_1_434 p))

private theorem ec48090_3878_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_48 ec48090_3878_1_17) (Nat.add ec48090_3878_1_276 ec48090_3878_1_281) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_552 p (ec48090_3878_1_528 p)

private theorem ec48090_3878_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_38 ec48090_3878_1_17) (Nat.add ec48090_3878_1_280 ec48090_3878_1_281) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_551 p (ec48090_3878_1_528 p)

private theorem ec48090_3878_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_358) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_358 Bool.false (nat_lit 127) (ec48090_3878_1_623 p)

private theorem ec48090_3878_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_399 Bool.false (nat_lit 127) (ec48090_3878_1_625 p)

private theorem ec48090_3878_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_94) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_94 (ec48090_3878_1_163 p) (ec48090_3878_1_258 p) (ec48090_3878_1_628 p)

private theorem ec48090_3878_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_94 (ec48090_3878_1_258 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_94 (ec48090_3878_1_163 p) (ec48090_3878_1_258 p) (ec48090_3878_1_628 p)

private theorem ec48090_3878_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_94) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_94 (ec48090_3878_1_163 p) (ec48090_3878_1_258 p) (ec48090_3878_1_628 p)

private theorem ec48090_3878_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_88 ec48090_3878_1_215 → @Eq Real ec48090_3878_1_88 ec48090_3878_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_226 ec48090_3878_1_215) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p ec48090_3878_1_19 ec48090_3878_1_88 ec48090_3878_1_226 ec48090_3878_1_215 (ec48090_3878_1_627 p)

private theorem ec48090_3878_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 3775871)) ec48090_3878_1_356) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_356 Bool.false (nat_lit 3775871) (ec48090_3878_1_629 p)

private theorem ec48090_3878_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_75 ec48090_3878_1_125 (ec48090_3878_1_209 p) (ec48090_3878_1_635 p)

private theorem ec48090_3878_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_75 ec48090_3878_1_125 (ec48090_3878_1_209 p) (ec48090_3878_1_635 p)

private theorem ec48090_3878_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_75 (ec48090_3878_1_209 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_75 ec48090_3878_1_125 (ec48090_3878_1_209 p) (ec48090_3878_1_635 p)

private theorem ec48090_3878_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_22 p) ec48090_3878_1_265 → @LE.le Real Real.instLE (ec48090_3878_1_163 p) (ec48090_3878_1_22 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_225 ec48090_3878_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_471 p (ec48090_3878_1_163 p) (ec48090_3878_1_22 p) ec48090_3878_1_225 ec48090_3878_1_265 (ec48090_3878_1_636 p)

private theorem ec48090_3878_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_218 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_401 ec48090_3878_1_218) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_401 ec48090_3878_1_218 Bool.false Bool.true (ec48090_3878_1_633 p)

private theorem ec48090_3878_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_359 ec48090_3878_1_329) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_359 ec48090_3878_1_329 Bool.false Bool.false (ec48090_3878_1_638 p)

private theorem ec48090_3878_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_192 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_131 p) (ec48090_3878_1_145 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_289 ec48090_3878_1_371) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_521 p (ec48090_3878_1_565 p)

private theorem ec48090_3878_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (ec48090_3878_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_63 (ec48090_3878_1_134 p) ec48090_3878_1_168 (ec48090_3878_1_641 p)

private theorem ec48090_3878_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_63 ec48090_3878_1_168 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_63 (ec48090_3878_1_134 p) ec48090_3878_1_168 (ec48090_3878_1_641 p)

private theorem ec48090_3878_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_63 (ec48090_3878_1_134 p) ec48090_3878_1_168 (ec48090_3878_1_641 p)

private theorem ec48090_3878_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3878_1_125)) (Nat.mul (nat_lit 594) ec48090_3878_1_222) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_465 p ec48090_3878_1_125 ec48090_3878_1_222 (nat_lit 594) (ec48090_3878_1_639 p)

private theorem ec48090_3878_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_15 ec48090_3878_1_274 → @Eq Real ec48090_3878_1_15 ec48090_3878_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_222 ec48090_3878_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p ec48090_3878_1_125 ec48090_3878_1_15 ec48090_3878_1_222 ec48090_3878_1_274 (ec48090_3878_1_639 p)

private theorem ec48090_3878_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_28 ec48090_3878_1_124 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_28 ec48090_3878_1_88 ec48090_3878_1_124 (ec48090_3878_1_647 p)

private theorem ec48090_3878_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_28) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_28 ec48090_3878_1_88 ec48090_3878_1_124 (ec48090_3878_1_647 p)

private theorem ec48090_3878_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_28) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_28 ec48090_3878_1_88 ec48090_3878_1_124 (ec48090_3878_1_647 p)

private theorem ec48090_3878_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_59 p) ec48090_3878_1_260 → @LE.le Real Real.instLE (ec48090_3878_1_134 p) (ec48090_3878_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_220 ec48090_3878_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_471 p (ec48090_3878_1_134 p) (ec48090_3878_1_59 p) ec48090_3878_1_220 ec48090_3878_1_260 (ec48090_3878_1_648 p)

private theorem ec48090_3878_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3878_1_17) ec48090_3878_1_283 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3878_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_223 ec48090_3878_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_471 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3878_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3878_1_17) ec48090_3878_1_223 ec48090_3878_1_283 (ec48090_3878_1_649 p)

private theorem ec48090_3878_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 ec48090_3878_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p ec48090_3878_1_2 ec48090_3878_1_18 ec48090_3878_1_92 (ec48090_3878_1_651 p)

private theorem ec48090_3878_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 ec48090_3878_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p ec48090_3878_1_2 ec48090_3878_1_18 ec48090_3878_1_92 (ec48090_3878_1_651 p)

private theorem ec48090_3878_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p) ec48090_3878_1_2 ec48090_3878_1_92 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_461 p ec48090_3878_1_2 ec48090_3878_1_18 ec48090_3878_1_92 (ec48090_3878_1_651 p)

private theorem ec48090_3878_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_60 p) ec48090_3878_1_298 → @LE.le Real Real.instLE ec48090_3878_1_88 (ec48090_3878_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_217 ec48090_3878_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_471 p ec48090_3878_1_88 (ec48090_3878_1_60 p) ec48090_3878_1_217 ec48090_3878_1_298 (ec48090_3878_1_653 p)

private theorem ec48090_3878_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) ec48090_3878_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3878_1_201 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_460 p (nat_lit 1) ec48090_3878_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 861092624)) (ec48090_3878_1_658 p)

private theorem ec48090_3878_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 861092624) ec48090_3878_1_201 (ec48090_3878_1_458 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3878_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3878_1_201 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_463 p (nat_lit 1) ec48090_3878_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 861092624)) (ec48090_3878_1_658 p)

private theorem ec48090_3878_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_38 ec48090_3878_1_280 → @Eq Real ec48090_3878_1_18 ec48090_3878_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_213 ec48090_3878_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p ec48090_3878_1_18 ec48090_3878_1_38 ec48090_3878_1_213 ec48090_3878_1_280 (ec48090_3878_1_656 p)

private theorem ec48090_3878_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_216 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3878_1_210 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_268 ec48090_3878_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_561 p (ec48090_3878_1_546 p)

private theorem ec48090_3878_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_268 ec48090_3878_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_663 p (ec48090_3878_1_208 p).1

private theorem ec48090_3878_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_125 ec48090_3878_1_221 → @Eq Real ec48090_3878_1_125 ec48090_3878_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_207 ec48090_3878_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p ec48090_3878_1_40 ec48090_3878_1_125 ec48090_3878_1_207 ec48090_3878_1_221 (ec48090_3878_1_661 p)

private theorem ec48090_3878_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_354 Bool.false (nat_lit 127) (ec48090_3878_1_664 p)

private theorem ec48090_3878_1_667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3878_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add (nat_lit 0) ec48090_3878_1_205) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_473 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3878_1_40 (nat_lit 0) ec48090_3878_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3878_1_462 p)) (ec48090_3878_1_660 p)

private theorem ec48090_3878_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add (nat_lit 0) ec48090_3878_1_205) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_667 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec48090_3878_1_669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_216 p) ec48090_3878_1_16) (Nat.add ec48090_3878_1_267 ec48090_3878_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_560 p (ec48090_3878_1_554 p)

private theorem ec48090_3878_1_670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 75432865)) ec48090_3878_1_211) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_211 Bool.true (nat_lit 75432865) (ec48090_3878_1_668 p)

private theorem ec48090_3878_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_48 ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_301 ec48090_3878_1_361) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_497 p (ec48090_3878_1_630 p)

private theorem ec48090_3878_1_672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_301 ec48090_3878_1_361) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_671 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3878_1_673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_60 p) ec48090_3878_1_14)) (Nat.add ec48090_3878_1_297 ec48090_3878_1_228) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_501 p (ec48090_3878_1_620 p)

private theorem ec48090_3878_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_396 Bool.false (nat_lit 127) (ec48090_3878_1_672 p)

private theorem ec48090_3878_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_163 p) ec48090_3878_1_224 → @Eq Real (ec48090_3878_1_163 p) (ec48090_3878_1_64 p ec48090_3878_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_350 ec48090_3878_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (ec48090_3878_1_64 p ec48090_3878_1_14) (ec48090_3878_1_163 p) ec48090_3878_1_350 ec48090_3878_1_224 (ec48090_3878_1_673 p)

private theorem ec48090_3878_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_397 ec48090_3878_1_411) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_397 ec48090_3878_1_411 Bool.false Bool.false (ec48090_3878_1_674 p)

private theorem ec48090_3878_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_59 p) (ec48090_3878_1_22 p))) (Nat.add ec48090_3878_1_262 ec48090_3878_1_264) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_571 p (ec48090_3878_1_562 p)

private theorem ec48090_3878_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (ec48090_3878_1_107 p) ec48090_3878_1_239 → @Eq Real (ec48090_3878_1_107 p) (ec48090_3878_1_68 p (ec48090_3878_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_349 ec48090_3878_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (ec48090_3878_1_68 p (ec48090_3878_1_22 p)) (ec48090_3878_1_107 p) ec48090_3878_1_349 ec48090_3878_1_239 (ec48090_3878_1_677 p)

private theorem ec48090_3878_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec48090_3878_1_88 (ec48090_3878_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_217 ec48090_3878_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_659 p (ec48090_3878_1_499 p)

private theorem ec48090_3878_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_217 ec48090_3878_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_679 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec48090_3878_1_66 (ec48090_3878_1_34 p) (ec48090_3878_1_91 p) ec48090_3878_1_432)

private theorem ec48090_3878_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 3782911)) ec48090_3878_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_336 Bool.false (nat_lit 3782911) (ec48090_3878_1_680 p)

private theorem ec48090_3878_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_287 ec48090_3878_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_540 p (ec48090_3878_1_613 p)

private theorem ec48090_3878_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_287 ec48090_3878_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_682 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_3878_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_370 ec48090_3878_1_374) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_609 p (ec48090_3878_1_541 p)

private theorem ec48090_3878_1_685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_286 ec48090_3878_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_539 p (ec48090_3878_1_617 p)

private theorem ec48090_3878_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_286 ec48090_3878_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_685 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_3878_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7167)) ec48090_3878_1_343) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_343 Bool.false (nat_lit 7167) (ec48090_3878_1_683 p)

private theorem ec48090_3878_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3878_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_250 ec48090_3878_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_585 p (ec48090_3878_1_566 p)

private theorem ec48090_3878_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_250 ec48090_3878_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_688 p (ec48090_3878_1_101 p).1

private theorem ec48090_3878_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_43 ec48090_3878_1_21)) (Nat.add ec48090_3878_1_279 ec48090_3878_1_235) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_550 p (ec48090_3878_1_611 p)

private theorem ec48090_3878_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_415 ec48090_3878_1_428) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_415 ec48090_3878_1_428 Bool.false Bool.false (ec48090_3878_1_684 p)

private theorem ec48090_3878_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 3782911)) ec48090_3878_1_341) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_341 Bool.false (nat_lit 3782911) (ec48090_3878_1_686 p)

private theorem ec48090_3878_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_347 ec48090_3878_1_339) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_347 ec48090_3878_1_339 Bool.false Bool.false (ec48090_3878_1_687 p)

private theorem ec48090_3878_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_344) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_344 Bool.false (nat_lit 127) (ec48090_3878_1_689 p)

private theorem ec48090_3878_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_42 ec48090_3878_1_20)) (Nat.add ec48090_3878_1_278 ec48090_3878_1_232) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_549 p (ec48090_3878_1_616 p)

private theorem ec48090_3878_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_14 ec48090_3878_1_229 → @Eq Real ec48090_3878_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_43 ec48090_3878_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_342 ec48090_3878_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_43 ec48090_3878_1_21) ec48090_3878_1_14 ec48090_3878_1_342 ec48090_3878_1_229 (ec48090_3878_1_690 p)

private theorem ec48090_3878_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3878_1_55 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_261 ec48090_3878_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_580 p (ec48090_3878_1_579 p)

private theorem ec48090_3878_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_261 ec48090_3878_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_697 p (ec48090_3878_1_106 p).2.1

private theorem ec48090_3878_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) ec48090_3878_1_19 ec48090_3878_1_227 → @Eq Real ec48090_3878_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_42 ec48090_3878_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_338 ec48090_3878_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_472 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_42 ec48090_3878_1_20) ec48090_3878_1_19 ec48090_3878_1_338 ec48090_3878_1_227 (ec48090_3878_1_695 p)

private theorem ec48090_3878_1_700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_348 ec48090_3878_1_355) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_348 ec48090_3878_1_355 Bool.false Bool.false (ec48090_3878_1_694 p)

private theorem ec48090_3878_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7551)) ec48090_3878_1_340) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_340 Bool.false (nat_lit 7551) (ec48090_3878_1_698 p)

private theorem ec48090_3878_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_15 ec48090_3878_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_222 ec48090_3878_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_650 p (ec48090_3878_1_538 p)

private theorem ec48090_3878_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_222 ec48090_3878_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_702 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec48090_3878_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3878_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_223 ec48090_3878_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_655 p (ec48090_3878_1_532 p)

private theorem ec48090_3878_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_223 ec48090_3878_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_704 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec48090_3878_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 22718335)) ec48090_3878_1_331) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_331 Bool.false (nat_lit 22718335) (ec48090_3878_1_703 p)

private theorem ec48090_3878_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_254 p) (ec48090_3878_1_126 p)) (Nat.add ec48090_3878_1_243 ec48090_3878_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_590 p (ec48090_3878_1_583 p)

private theorem ec48090_3878_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_38 ec48090_3878_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_269 ec48090_3878_1_360) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_556 p (ec48090_3878_1_631 p)

private theorem ec48090_3878_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_269 ec48090_3878_1_360) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_708 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3878_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 88744)) ec48090_3878_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_335 Bool.false (nat_lit 88744) (ec48090_3878_1_705 p)

private theorem ec48090_3878_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_333 ec48090_3878_1_337) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_333 ec48090_3878_1_337 Bool.false Bool.false (ec48090_3878_1_706 p)

private theorem ec48090_3878_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_394) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_394 Bool.false (nat_lit 127) (ec48090_3878_1_709 p)

private theorem ec48090_3878_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_395 ec48090_3878_1_362) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_395 ec48090_3878_1_362 Bool.false Bool.false (ec48090_3878_1_712 p)

private theorem ec48090_3878_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_18 ec48090_3878_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_213 ec48090_3878_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_662 p (ec48090_3878_1_545 p)

private theorem ec48090_3878_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_213 ec48090_3878_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_714 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec48090_3878_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec48090_3878_1_163 p) (ec48090_3878_1_22 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_225 ec48090_3878_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_642 p (ec48090_3878_1_563 p)

private theorem ec48090_3878_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_327 Bool.false (nat_lit 127) (ec48090_3878_1_715 p)

private theorem ec48090_3878_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_225 ec48090_3878_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_716 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_3878_1_151 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3878_1_13 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) ec48090_3878_1_158 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_151 p) (nat_lit 0) ec48090_3878_1_85 (ec48090_3878_1_189 p) (ec48090_3878_1_311 p) (nat_lit 0) ((by decide +kernel)) (ec48090_3878_1_233 p Bool.true Bool.false (ec48090_3878_1_199 p Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3878_1_185 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_34 p) (nat_lit 0) ec48090_3878_1_62 (ec48090_3878_1_188 p) (ec48090_3878_1_351 p) (ec48090_3878_1_434 p))) (ec48090_3878_1_418 p))))

private theorem ec48090_3878_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7167)) ec48090_3878_1_324) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_324 Bool.false (nat_lit 7167) (ec48090_3878_1_718 p)

private theorem ec48090_3878_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec48090_3878_1_162 p) (ec48090_3878_1_296 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_236 ec48090_3878_1_242) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_614 p (ec48090_3878_1_593 p)

private theorem ec48090_3878_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec48090_3878_1_134 p) (ec48090_3878_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_220 ec48090_3878_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_654 p (ec48090_3878_1_569 p)

private theorem ec48090_3878_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_220 ec48090_3878_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_721 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_3878_1_128 p) (ec48090_3878_1_29 p) (ec48090_3878_1_140 p) (ec48090_3878_1_440 p))

private theorem ec48090_3878_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_3878_1_107 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_241 ec48090_3878_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_610 p (ec48090_3878_1_605 p)

private theorem ec48090_3878_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_241 ec48090_3878_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_723 p (ec48090_3878_1_138 p).2.1

private theorem ec48090_3878_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7551)) ec48090_3878_1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_320 Bool.false (nat_lit 7551) (ec48090_3878_1_722 p)

private theorem ec48090_3878_1_726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3878_1_462 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_59 p) ec48090_3878_1_18) (Nat.add ec48090_3878_1_260 ec48090_3878_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_570 p (ec48090_3878_1_657 p)

private theorem ec48090_3878_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_323) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_323 Bool.false (nat_lit 127) (ec48090_3878_1_724 p)

private theorem ec48090_3878_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_134 p) (ec48090_3878_1_135 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_253 ec48090_3878_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_581 p (ec48090_3878_1_646 p)

private theorem ec48090_3878_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_253 ec48090_3878_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_728 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3878_1_128 p) (ec48090_3878_1_130 p) (ec48090_3878_1_69 p))

private theorem ec48090_3878_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_326 ec48090_3878_1_346) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_326 ec48090_3878_1_346 Bool.false Bool.false (ec48090_3878_1_727 p)

private theorem ec48090_3878_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7551)) ec48090_3878_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_318 Bool.false (nat_lit 7551) (ec48090_3878_1_729 p)

private theorem ec48090_3878_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_129 p) (ec48090_3878_1_68 p ec48090_3878_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_306 ec48090_3878_1_317) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_468 p (ec48090_3878_1_129 p) (ec48090_3878_1_68 p ec48090_3878_1_18) ec48090_3878_1_306 ec48090_3878_1_317 (ec48090_3878_1_463 p ec48090_3878_1_200 (ec48090_3878_1_129 p) (ec48090_3878_1_457 p) (ec48090_3878_1_459 p)) (ec48090_3878_1_726 p)

private theorem ec48090_3878_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_306 ec48090_3878_1_317) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_732 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3878_1_123 p) (ec48090_3878_1_29 p) Bool.false (nat_lit 4) (nat_lit 1) (ec48090_3878_1_132 p) ((by decide +kernel))).1 (ec48090_3878_1_441 p))

private theorem ec48090_3878_1_734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 127)) ec48090_3878_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_388 Bool.false (nat_lit 127) (ec48090_3878_1_733 p)

private theorem ec48090_3878_1_735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_254 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_216 p) ec48090_3878_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_244 ec48090_3878_1_353) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_594 p (ec48090_3878_1_669 p)

private theorem ec48090_3878_1_736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_376 ec48090_3878_1_330) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_516 p (ec48090_3878_1_717 p)

private theorem ec48090_3878_1_737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_88 ec48090_3878_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_226 ec48090_3878_1_215) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_637 p (ec48090_3878_1_652 p)

private theorem ec48090_3878_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_226 ec48090_3878_1_215) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_737 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec48090_3878_1_66 Bool.false (nat_lit 1000000) (nat_lit 1) ec48090_3878_1_41)

private theorem ec48090_3878_1_739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 3782911)) ec48090_3878_1_314) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_314 Bool.false (nat_lit 3782911) (ec48090_3878_1_738 p)

private theorem ec48090_3878_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_315 ec48090_3878_1_378) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_315 ec48090_3878_1_378 Bool.false Bool.false (ec48090_3878_1_739 p)

private theorem ec48090_3878_1_741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_125 ec48090_3878_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_207 ec48090_3878_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_665 p (ec48090_3878_1_640 p)

private theorem ec48090_3878_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_207 ec48090_3878_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_741 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_3878_1_125 ec48090_3878_1_40 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec48090_3878_1_743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_107 p) (ec48090_3878_1_68 p (ec48090_3878_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_349 ec48090_3878_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_678 p (ec48090_3878_1_598 p)

private theorem ec48090_3878_1_744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 75432865)) ec48090_3878_1_309) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_309 Bool.false (nat_lit 75432865) (ec48090_3878_1_742 p)

private theorem ec48090_3878_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_401 ec48090_3878_1_218) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_643 p (ec48090_3878_1_670 p)

private theorem ec48090_3878_1_746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_312 ec48090_3878_1_319) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_312 ec48090_3878_1_319 Bool.false Bool.false (ec48090_3878_1_744 p)

private theorem ec48090_3878_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_163 p) (ec48090_3878_1_64 p ec48090_3878_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_350 ec48090_3878_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_675 p (ec48090_3878_1_634 p)

private theorem ec48090_3878_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_392 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_409 ec48090_3878_1_392) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_409 ec48090_3878_1_392 Bool.true Bool.false (ec48090_3878_1_745 p)

private theorem ec48090_3878_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_350 ec48090_3878_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_747 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3878_1_151 p) (ec48090_3878_1_34 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec48090_3878_1_149 p) ((by decide +kernel))).1 (ec48090_3878_1_434 p))

private theorem ec48090_3878_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7167)) ec48090_3878_1_381) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_381 Bool.false (nat_lit 7167) (ec48090_3878_1_749 p)

private theorem ec48090_3878_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_321 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_385 ec48090_3878_1_321) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_385 ec48090_3878_1_321 Bool.false Bool.false (ec48090_3878_1_750 p)

private theorem ec48090_3878_1_752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_43 ec48090_3878_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_342 ec48090_3878_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_696 p (ec48090_3878_1_619 p)

private theorem ec48090_3878_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_342 ec48090_3878_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_752 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3878_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3878_1_296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3878_1_254 p) (ec48090_3878_1_126 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_240 ec48090_3878_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_601 p (ec48090_3878_1_707 p)

private theorem ec48090_3878_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 7167)) ec48090_3878_1_380) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_380 Bool.false (nat_lit 7167) (ec48090_3878_1_753 p)

private theorem ec48090_3878_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec48090_3878_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3878_1_42 ec48090_3878_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_338 ec48090_3878_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_699 p (ec48090_3878_1_626 p)

private theorem ec48090_3878_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_338 ec48090_3878_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_756 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3878_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_383 ec48090_3878_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_383 ec48090_3878_1_345 Bool.false Bool.false (ec48090_3878_1_755 p)

private theorem ec48090_3878_1_759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.mul (Nat.succ (nat_lit 3782911)) ec48090_3878_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_464 p ec48090_3878_1_377 Bool.false (nat_lit 3782911) (ec48090_3878_1_757 p)

private theorem ec48090_3878_1_760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_395 ec48090_3878_1_362) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_713 p (ec48090_3878_1_632 p)

private theorem ec48090_3878_1_761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_417 ec48090_3878_1_405) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_417 ec48090_3878_1_405 Bool.false Bool.false (ec48090_3878_1_760 p)

private theorem ec48090_3878_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_348 ec48090_3878_1_355) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_700 p (ec48090_3878_1_666 p)

private theorem ec48090_3878_1_763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_359 ec48090_3878_1_329) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_644 p (ec48090_3878_1_719 p)

private theorem ec48090_3878_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_347 ec48090_3878_1_339) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_693 p (ec48090_3878_1_681 p)

private theorem ec48090_3878_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_407 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_406 ec48090_3878_1_407) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_406 ec48090_3878_1_407 Bool.false Bool.false (ec48090_3878_1_764 p)

private theorem ec48090_3878_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_333 ec48090_3878_1_337) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_711 p (ec48090_3878_1_710 p)

private theorem ec48090_3878_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_397 ec48090_3878_1_411) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_676 p (ec48090_3878_1_736 p)

private theorem ec48090_3878_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_326 ec48090_3878_1_346) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_730 p (ec48090_3878_1_701 p)

private theorem ec48090_3878_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_408 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_404 ec48090_3878_1_408) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_404 ec48090_3878_1_408 Bool.false Bool.false (ec48090_3878_1_768 p)

private theorem ec48090_3878_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_383 ec48090_3878_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_758 p (ec48090_3878_1_692 p)

private theorem ec48090_3878_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_312 ec48090_3878_1_319) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_746 p (ec48090_3878_1_731 p)

private theorem ec48090_3878_1_772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_385 ec48090_3878_1_321) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_751 p (ec48090_3878_1_725 p)

private theorem ec48090_3878_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_315 ec48090_3878_1_378) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_740 p (ec48090_3878_1_759 p)

private theorem ec48090_3878_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_410 ec48090_3878_1_414) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_410 ec48090_3878_1_414 Bool.false Bool.false (ec48090_3878_1_773 p)

private theorem ec48090_3878_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_415 ec48090_3878_1_428) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_691 p (ec48090_3878_1_767 p)

private theorem ec48090_3878_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_406 ec48090_3878_1_407) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_765 p (ec48090_3878_1_763 p)

private theorem ec48090_3878_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_417 ec48090_3878_1_405) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_761 p (ec48090_3878_1_766 p)

private theorem ec48090_3878_1_778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_446 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_438 ec48090_3878_1_446) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_438 ec48090_3878_1_446 Bool.false Bool.false (ec48090_3878_1_777 p)

private theorem ec48090_3878_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_404 ec48090_3878_1_408) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_769 p (ec48090_3878_1_762 p)

private theorem ec48090_3878_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_409 ec48090_3878_1_392) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_748 p (ec48090_3878_1_771 p)

private theorem ec48090_3878_1_781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_426 ec48090_3878_1_429) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_426 ec48090_3878_1_429 Bool.true Bool.false (ec48090_3878_1_780 p)

private theorem ec48090_3878_1_782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_410 ec48090_3878_1_414) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_774 p (ec48090_3878_1_770 p)

private theorem ec48090_3878_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_436 ec48090_3878_1_430) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_436 ec48090_3878_1_430 Bool.false Bool.false (ec48090_3878_1_782 p)

private theorem ec48090_3878_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_438 ec48090_3878_1_446) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_778 p (ec48090_3878_1_775 p)

private theorem ec48090_3878_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_426 ec48090_3878_1_429) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_781 p (ec48090_3878_1_779 p)

private theorem ec48090_3878_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_451 ec48090_3878_1_477) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_451 ec48090_3878_1_477 Bool.true Bool.false (ec48090_3878_1_785 p)

private theorem ec48090_3878_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_436 ec48090_3878_1_430) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_783 p (ec48090_3878_1_776 p)

private theorem ec48090_3878_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_478 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_455 ec48090_3878_1_478) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_470 p ec48090_3878_1_455 ec48090_3878_1_478 Bool.false Bool.true (ec48090_3878_1_787 p)

private theorem ec48090_3878_1_789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_451 ec48090_3878_1_477) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_786 p (ec48090_3878_1_784 p)

private theorem ec48090_3878_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) ec48090_3878_1_480 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3878_1_462 p) (Nat.add ec48090_3878_1_479 ec48090_3878_1_480) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3878_1_488 p (ec48090_3878_1_789 p)

private theorem ec48090_3878_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p)) → @LT.lt Real Real.instLT (ec48090_3878_1_157 p) (ec48090_3878_1_293 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48090_3878_1_293 p) (ec48090_3878_1_157 p) h

private theorem ec48090_3878_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_293 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_157 p) (ec48090_3878_1_293 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec48090_3878_1_103 p) ec48090_3878_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1 (ec48090_3878_1_791 p h)

private theorem ec48090_3878_1_793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3878_1_29 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p))) ↦ (ec48090_3878_1_77 p).1 (ec48090_3878_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3878_1_116 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec48090_3878_1_101 p).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_151 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec48090_3878_1_26 (ec48090_3878_1_178 p) ec48090_3878_1_158 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_151 p) (nat_lit 0) ec48090_3878_1_85 (ec48090_3878_1_189 p) (ec48090_3878_1_311 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec48090_3878_1_233 p Bool.false Bool.false (ec48090_3878_1_199 p Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3878_1_185 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_34 p) (nat_lit 0) ec48090_3878_1_62 (ec48090_3878_1_188 p) (ec48090_3878_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec48090_3878_1_418 p))) (ec48090_3878_1_13 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3878_1_116 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3878_1_116 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3878_1_293 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec48090_3878_1_292 p).1 (ec48090_3878_1_90 p)) (ec48090_3878_1_792 p h)))))

private theorem ec48090_3878_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_214 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3878_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3878_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3878_1_249 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3878_1_116 p) (ec48090_3878_1_214 p)).2.2.2.2.2.1 (ec48090_3878_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec48090_3878_1_33 (ec48090_3878_1_357 p) (Nat.add ec48090_3878_1_95 ec48090_3878_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_249 p) (nat_lit 0) (ec48090_3878_1_49 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3878_1_364 p)) (ec48090_3878_1_367 p (nat_lit 1) (ec48090_3878_1_249 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec48090_3878_1_423 p)) (nat_lit 19) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3878_1_364 p) ec48090_3878_1_95 ec48090_3878_1_118 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3878_1_364 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_293 p) (nat_lit 0) ec48090_3878_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3878_1_364 p)) (ec48090_3878_1_366 p ec48090_3878_1_10 (ec48090_3878_1_293 p) (ec48090_3878_1_259 p) (ec48090_3878_1_365 p)) (ec48090_3878_1_792 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_3878_1_364 p) (ec48090_3878_1_293 p) (ec48090_3878_1_252 p) ec48090_3878_1_80 ec48090_3878_1_82 (ec48090_3878_1_367 p ec48090_3878_1_10 (ec48090_3878_1_293 p) (ec48090_3878_1_259 p) (ec48090_3878_1_365 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_3878_1_364 p) (ec48090_3878_1_249 p) ec48090_3878_1_61 (nat_lit 20) (ec48090_3878_1_366 p (nat_lit 1) (ec48090_3878_1_249 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec48090_3878_1_423 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec48090_3878_1_116 p) (ec48090_3878_1_248 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec48090_3878_1_214 p)) (ec48090_3878_1_293 p) (ec48090_3878_1_252 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48090_3878_1_141 p (ec48090_3878_1_248 p)) (ec48090_3878_1_293 p) (ec48090_3878_1_308 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48090_3878_1_116 p) (ec48090_3878_1_248 p) (ec48090_3878_1_159 p) (ec48090_3878_1_271 p) (ec48090_3878_1_308 p) (ec48090_3878_1_121 p) (ec48090_3878_1_251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec48090_3878_1_248 p) (ec48090_3878_1_159 p) ec48090_3878_1_40 (ec48090_3878_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48090_3878_1_159 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48090_3878_1_248 p) (ec48090_3878_1_116 p) (ec48090_3878_1_271 p) (ec48090_3878_1_159 p) (ec48090_3878_1_308 p) (ec48090_3878_1_251 p) (ec48090_3878_1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec48090_3878_1_248 p) ec48090_3878_1_40 (ec48090_3878_1_159 p) (ec48090_3878_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48090_3878_1_159 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec48090_3878_1_116 p) (nat_lit 20) (ec48090_3878_1_214 p) (ec48090_3878_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec48090_3878_1_249 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3878_1_248 p) (ec48090_3878_1_214 p) Bool.false (nat_lit 20) (nat_lit 0) (ec48090_3878_1_246 p)))))))

private theorem ec48090_3878_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p))) ↦ ec48090_3878_1_486 p (ec48090_3878_1_790 p (ec48090_3878_1_788 p (ec48090_3878_1_470 p ec48090_3878_1_443 ec48090_3878_1_449 Bool.false Bool.true (ec48090_3878_1_470 p ec48090_3878_1_422 ec48090_3878_1_412 Bool.false Bool.false (ec48090_3878_1_470 p ec48090_3878_1_382 ec48090_3878_1_403 Bool.false Bool.false (ec48090_3878_1_464 p ec48090_3878_1_379 Bool.false (nat_lit 127) (ec48090_3878_1_754 p ((ec48090_3878_1_292 p).2.1 (ec48090_3878_1_792 p h)))) (ec48090_3878_1_608 p)) (ec48090_3878_1_772 p)) (ec48090_3878_1_470 p ec48090_3878_1_420 ec48090_3878_1_433 Bool.false Bool.true (ec48090_3878_1_470 p ec48090_3878_1_391 ec48090_3878_1_389 Bool.false Bool.false (ec48090_3878_1_464 p ec48090_3878_1_390 Bool.false (nat_lit 127) (ec48090_3878_1_735 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3878_1_248 p) (ec48090_3878_1_214 p) Bool.false (nat_lit 20) (nat_lit 1) (ec48090_3878_1_246 p) ((by decide +kernel))).1 (ec48090_3878_1_794 p h)))) (ec48090_3878_1_734 p)) (ec48090_3878_1_470 p ec48090_3878_1_387 ec48090_3878_1_416 Bool.false Bool.true (ec48090_3878_1_464 p ec48090_3878_1_386 Bool.false (nat_lit 7679) (ec48090_3878_1_743 p ((ec48090_3878_1_77 p).2.2.2.2.2.2.2.2.2.2.1 (ec48090_3878_1_793 p h)))) (ec48090_3878_1_470 p ec48090_3878_1_325 ec48090_3878_1_400 Bool.true Bool.false (ec48090_3878_1_464 p ec48090_3878_1_322 Bool.true (nat_lit 127) (ec48090_3878_1_720 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec48090_3878_1_157 p) (ec48090_3878_1_293 p) (ec48090_3878_1_791 p h) ((ec48090_3878_1_138 p).1 (ec48090_3878_1_793 p h))))) (ec48090_3878_1_464 p ec48090_3878_1_398 Bool.false (nat_lit 127) (ec48090_3878_1_645 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3878_1_122 p) (ec48090_3878_1_142 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3878_1_184 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3878_1_184 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3878_1_193 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_190 p).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_206 p) (ec48090_3878_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3878_1_206 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3878_1_206 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3878_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3878_1_208 p).2.2.2.2 (ec48090_3878_1_794 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec48090_3878_1_206 p) (ec48090_3878_1_193 p) (ec48090_3878_1_334 p)))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- If `u` is the support function of the letter body, we can pay for
everything controlled by the length of a move using the free knowledge body
whose support is the max on the right. -/
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates_q846 p).2.2.1.le) (by positivity))
      _ ≤ _ := by
        exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q)) (ec48090_3697_1_1013_q846 p c Q h))
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48090_3878_1_293 p) (ec48090_3878_1_157 p)) (ec48090_3878_1_795 p))

theorem Grid.peel_q846_oai
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  add P Q := by
    unfold Frame.h
    rw [c.ell_add, mul_add]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  wall := c.h_wall
  letter P := by
    by_cases h : c.Ix.interior P
    · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
        (hu P)
    · exact (c.h_wall P).trans (wx P h)
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates_q846 p]) hw.1.le]
  slow src dst fast P Q hs hd := by
    have h0 := le_max_of_le_left (c := p.V * Q 0) (hu Q)
    refine max_le ?_ h0
    by_cases he : 0 < c.ell (P + Q)
    · refine le_trans ?_ (c.pay wx Q)
      rw [mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ (rates_q846 p).2.2.1).mpr
      have cover := g.fan.inside_subset_cover
      linarith only [g.control_fast_q846 (cover _ hs) (cover _ hd) fast he]
    · linarith only [he, h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.peel_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.peel_q846_oai
