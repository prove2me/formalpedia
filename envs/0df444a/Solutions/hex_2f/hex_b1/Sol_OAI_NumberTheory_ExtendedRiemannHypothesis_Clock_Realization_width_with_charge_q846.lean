-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_with_charge_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:19:13.880322+00:00
-- url     : https://prove2.me/submissions/35f772c6-3a06-40fb-b0c1-39f261399a9a

import Lean
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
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
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001
import Definitions.hex_3e.hex_63.Def_OAIQ846ER004
import Theorems.hex_be.hex_c7.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4268_q846
import Theorems.hex_a4.hex_7a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4269_q846
import Theorems.hex_e0.hex_cc.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4297_q846
import Theorems.hex_1f.hex_dc.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4310_q846
import Theorems.hex_3a.hex_49.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4323_q846
import Theorems.hex_2a.hex_fb.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4324_q846
import Theorems.hex_94.hex_a9.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4337_q846
import Theorems.hex_c2.hex_f2.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_ec53995_4549_1_4338_q846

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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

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

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

private theorem ec53995_1246_1_15 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_1246_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_1246_1_11 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_1246_1_11

private theorem ec53995_1246_1_32 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_1246_1_11) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_1246_1_11 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_1246_1_63 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_65 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_14 ec53995_1246_1_49 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_68 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_1 ec53995_1246_1_34 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65

private theorem ec53995_1246_1_140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_52 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_52 (ec53995_1246_1_138 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_52 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_154 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (Nat.add ec53995_1246_1_36 ec53995_1246_1_40) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 (nat_lit 0) (ec53995_1246_1_18 ec53995_1246_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_1246_1_67) (ec53995_1246_1_63 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1246_1_67 ec53995_1246_1_36 ec53995_1246_1_40 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1246_1_67 ec53995_1246_1_27 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1246_1_67 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_17 (nat_lit 0) ec53995_1246_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_1246_1_67) (ec53995_1246_1_68 (nat_lit 1) ec53995_1246_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1246_1_111) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1246_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_1246_1_17) ec53995_1246_1_26 ec53995_1246_1_30 ec53995_1246_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1246_1_67 ec53995_1246_1_17 ec53995_1246_1_22 (nat_lit 1000000) (ec53995_1246_1_63 (nat_lit 1) ec53995_1246_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1246_1_111)) (ec53995_1246_1_68 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_1246_1_26 ec53995_1246_1_17 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_1246_1_15)))

private theorem ec53995_1246_1_155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_47 (ec53995_1246_1_136 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_47 (ec53995_1246_1_44 p) (ec53995_1246_1_136 p) (ec53995_1246_1_143 p)

private theorem ec53995_1246_1_156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_43 (ec53995_1246_1_133 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_43 (ec53995_1246_1_51 p) (ec53995_1246_1_133 p) (ec53995_1246_1_155 p)

private theorem ec53995_1246_1_157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_41 (ec53995_1246_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p)

private theorem ec53995_1246_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_39 (ec53995_1246_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)

private theorem ec53995_1246_1_159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_38 (ec53995_1246_1_127 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)

private theorem ec53995_1246_1_160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_37 (ec53995_1246_1_123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p)

private theorem ec53995_1246_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_52 ec53995_1246_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_140 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)

private theorem ec53995_1246_1_162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_33 (ec53995_1246_1_116 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)

private theorem ec53995_1246_1_163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_29 (ec53995_1246_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)

private theorem ec53995_1246_1_169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1246_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) ec53995_1246_1_7 ec53995_1246_1_112 ec53995_1246_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1246_1_142 p) ec53995_1246_1_16 ec53995_1246_1_5 ec53995_1246_1_83 ec53995_1246_1_85 (ec53995_1246_1_146 p ec53995_1246_1_6 ec53995_1246_1_81 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p))) (ec53995_1246_1_140 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p))) (ec53995_1246_1_144 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p))

private theorem ec53995_1246_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_169 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_1246_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_70 ec53995_1246_1_74) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_148 p ec53995_1246_1_31 (ec53995_1246_1_23 p) ec53995_1246_1_70 ec53995_1246_1_74 (ec53995_1246_1_140 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)) (ec53995_1246_1_144 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1246_1_26 (ec53995_1246_1_13 p) (ec53995_1246_1_32 p) ec53995_1246_1_154)

private theorem ec53995_1246_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_99 Bool.false (nat_lit 838860543) (ec53995_1246_1_171 p)

private theorem ec53995_1246_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_110 ec53995_1246_1_117) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_110 ec53995_1246_1_117 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_108 Bool.false (nat_lit 5033163263) (ec53995_1246_1_149 p ec53995_1246_1_42 ec53995_1246_1_6 ec53995_1246_1_76 ec53995_1246_1_82 (ec53995_1246_1_161 p) (ec53995_1246_1_144 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1246_1_147 p ec53995_1246_1_115 Bool.false (nat_lit 838860543) (ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_1246_1_8) ec53995_1246_1_5 ec53995_1246_1_88 ec53995_1246_1_84 (ec53995_1246_1_146 p ec53995_1246_1_8 ec53995_1246_1_86 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (ec53995_1246_1_144 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec53995_1246_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_114 ec53995_1246_1_101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_114 ec53995_1246_1_101 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_113 Bool.false (nat_lit 19660793) (ec53995_1246_1_148 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_1246_1_8) ec53995_1246_1_78 ec53995_1246_1_90 (ec53995_1246_1_146 p ec53995_1246_1_42 ec53995_1246_1_76 (nat_lit 594) (ec53995_1246_1_161 p)) (ec53995_1246_1_150 p ec53995_1246_1_8 ec53995_1246_1_87 (nat_lit 256) (ec53995_1246_1_144 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (ec53995_1246_1_175 p)

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

private theorem ec53995_4367_1_22 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4367_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4367_1_14 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4367_1_14

private theorem ec53995_4367_1_23 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_12 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4367_1_12 p)

private theorem ec53995_4367_1_35 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_4367_1_37 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53995_4367_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53995_4367_1_13) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53995_4367_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec53995_4367_1_46 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4367_1_14) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4367_1_14 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_4367_1_58 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53995_4367_1_54 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53995_4367_1_54 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53995_4367_1_54 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec53995_4367_1_60 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_59 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_59 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4367_1_59 p)

private theorem ec53995_4367_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53995_4367_1_36 (ec53995_4367_1_11 p)) (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4367_1_36 (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4367_1_13)

private theorem ec53995_4367_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LT.lt Real Real.instLT (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LE.le Real Real.instLE (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LE.le Real Real.instLE (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LE.le Real Real.instLE (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_12 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_65 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_12 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_65 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)

private theorem ec53995_4367_1_85 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 ec53995_4367_1_17 ec53995_4367_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72

private theorem ec53995_4367_1_89 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72

private theorem ec53995_4367_1_91 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4367_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72

private theorem ec53995_4367_1_109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4367_1_16 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)

private theorem ec53995_4367_1_111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_16 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)

private theorem ec53995_4367_1_112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) ec53995_4367_1_16 (ec53995_4367_1_98 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)

private theorem ec53995_4367_1_142 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 ec53995_4367_1_1 ec53995_4367_1_47 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 ec53995_4367_1_1 ec53995_4367_1_38 ec53995_4367_1_47 ec53995_4367_1_85

private theorem ec53995_4367_1_162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) ec53995_4367_1_2 (ec53995_4367_1_75 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) ec53995_4367_1_2 (ec53995_4367_1_11 p) (ec53995_4367_1_75 p) (ec53995_4367_1_112 p)

private theorem ec53995_4367_1_186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_81 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_81 (ec53995_4367_1_185 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4367_1_81 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_201 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 (Nat.add ec53995_4367_1_52 ec53995_4367_1_62) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_38 (nat_lit 0) (ec53995_4367_1_25 ec53995_4367_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4367_1_87) (ec53995_4367_1_89 ec53995_4367_1_1 ec53995_4367_1_38 ec53995_4367_1_47 ec53995_4367_1_85) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4367_1_87 ec53995_4367_1_52 ec53995_4367_1_62 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4367_1_87 ec53995_4367_1_39 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4367_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_18 (nat_lit 0) ec53995_4367_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4367_1_87) (ec53995_4367_1_91 (nat_lit 1) ec53995_4367_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4367_1_142) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4367_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4367_1_18) ec53995_4367_1_38 ec53995_4367_1_43 ec53995_4367_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4367_1_87 ec53995_4367_1_18 ec53995_4367_1_29 (nat_lit 1000000) (ec53995_4367_1_89 (nat_lit 1) ec53995_4367_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4367_1_142)) (ec53995_4367_1_91 ec53995_4367_1_1 ec53995_4367_1_38 ec53995_4367_1_47 ec53995_4367_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4367_1_38 ec53995_4367_1_18 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4367_1_22)))

private theorem ec53995_4367_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_10 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_38 (ec53995_4367_1_10 p) ec53995_4367_1_201 (ec53995_4367_1_46 p)

private theorem ec53995_4367_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_12 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_10 p) (ec53995_4367_1_12 p) (ec53995_4367_1_202 p) (ec53995_4367_1_35 p)

private theorem ec53995_4367_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_77 (ec53995_4367_1_184 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_77 (ec53995_4367_1_31 p) (ec53995_4367_1_184 p) (ec53995_4367_1_189 p)

private theorem ec53995_4367_1_205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_74 (ec53995_4367_1_182 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_74 ec53995_4367_1_45 (ec53995_4367_1_182 p) (ec53995_4367_1_204 p)

private theorem ec53995_4367_1_206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_71 (ec53995_4367_1_181 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_71 ec53995_4367_1_7 (ec53995_4367_1_181 p) (ec53995_4367_1_205 p)

private theorem ec53995_4367_1_207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4367_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_81 ec53995_4367_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_187 p ec53995_4367_1_71 ec53995_4367_1_7 (ec53995_4367_1_181 p) (ec53995_4367_1_205 p)

private theorem ec53995_4367_1_208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_67 (ec53995_4367_1_178 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_67 (ec53995_4367_1_32 p) (ec53995_4367_1_178 p) (ec53995_4367_1_206 p)

private theorem ec53995_4367_1_209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_63 (ec53995_4367_1_177 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_63 (ec53995_4367_1_68 p) (ec53995_4367_1_177 p) (ec53995_4367_1_208 p)

private theorem ec53995_4367_1_210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_57 (ec53995_4367_1_173 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_57 (ec53995_4367_1_96 p) (ec53995_4367_1_173 p) (ec53995_4367_1_209 p)

private theorem ec53995_4367_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_56 (ec53995_4367_1_166 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_56 (ec53995_4367_1_90 p) (ec53995_4367_1_166 p) (ec53995_4367_1_210 p)

private theorem ec53995_4367_1_212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_53 (ec53995_4367_1_163 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_53 (ec53995_4367_1_33 p) (ec53995_4367_1_163 p) (ec53995_4367_1_211 p)

private theorem ec53995_4367_1_213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_48 (ec53995_4367_1_155 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_48 ec53995_4367_1_6 (ec53995_4367_1_155 p) (ec53995_4367_1_212 p)

private theorem ec53995_4367_1_214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_41 (ec53995_4367_1_143 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_41 ec53995_4367_1_9 (ec53995_4367_1_143 p) (ec53995_4367_1_213 p)

private theorem ec53995_4367_1_215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4367_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_81 ec53995_4367_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_187 p ec53995_4367_1_26 ec53995_4367_1_66 (ec53995_4367_1_130 p) (ec53995_4367_1_214 p)

private theorem ec53995_4367_1_216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_26 (ec53995_4367_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_26 ec53995_4367_1_66 (ec53995_4367_1_130 p) (ec53995_4367_1_214 p)

private theorem ec53995_4367_1_217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_15 (ec53995_4367_1_118 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_15 ec53995_4367_1_8 (ec53995_4367_1_118 p) (ec53995_4367_1_216 p)

private theorem ec53995_4367_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_0 (ec53995_4367_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_0 ec53995_4367_1_18 (ec53995_4367_1_94 p) (ec53995_4367_1_217 p)

private theorem ec53995_4367_1_219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 2677)) ec53995_4367_1_99) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_99 Bool.true (nat_lit 2677) (ec53995_4367_1_197 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_18 (nat_lit 0) ec53995_4367_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4367_1_188 p)) (ec53995_4367_1_190 p ec53995_4367_1_0 ec53995_4367_1_18 (ec53995_4367_1_94 p) (ec53995_4367_1_217 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec53995_4367_1_220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_103 ec53995_4367_1_136) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_103 ec53995_4367_1_136 Bool.true Bool.false (ec53995_4367_1_219 p)

private theorem ec53995_4367_1_221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_45 ec53995_4367_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_97 ec53995_4367_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p ec53995_4367_1_8 ec53995_4367_1_45 ec53995_4367_1_97 ec53995_4367_1_131 (ec53995_4367_1_187 p ec53995_4367_1_15 ec53995_4367_1_8 (ec53995_4367_1_118 p) (ec53995_4367_1_216 p)) (ec53995_4367_1_190 p ec53995_4367_1_74 ec53995_4367_1_45 (ec53995_4367_1_182 p) (ec53995_4367_1_204 p))

private theorem ec53995_4367_1_222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_97 ec53995_4367_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_221 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53995_4367_1_38 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4367_1_22)

private theorem ec53995_4367_1_223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p))) (Nat.add ec53995_4367_1_114 ec53995_4367_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_194 p (ec53995_4367_1_33 p) (ec53995_4367_1_68 p) ec53995_4367_1_114 ec53995_4367_1_124 (ec53995_4367_1_187 p ec53995_4367_1_53 (ec53995_4367_1_33 p) (ec53995_4367_1_163 p) (ec53995_4367_1_211 p)) (ec53995_4367_1_187 p ec53995_4367_1_63 (ec53995_4367_1_68 p) (ec53995_4367_1_177 p) (ec53995_4367_1_208 p))

private theorem ec53995_4367_1_224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9)) (Nat.add ec53995_4367_1_129 ec53995_4367_1_106) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_194 p ec53995_4367_1_24 ec53995_4367_1_9 ec53995_4367_1_129 ec53995_4367_1_106 (ec53995_4367_1_192 p ec53995_4367_1_7 ec53995_4367_1_127 (nat_lit 6) (ec53995_4367_1_207 p)) (ec53995_4367_1_187 p ec53995_4367_1_41 ec53995_4367_1_9 (ec53995_4367_1_143 p) (ec53995_4367_1_213 p))

private theorem ec53995_4367_1_225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_90 p) (ec53995_4367_1_96 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_121 ec53995_4367_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (ec53995_4367_1_96 p) (ec53995_4367_1_90 p) ec53995_4367_1_121 ec53995_4367_1_120 (ec53995_4367_1_187 p ec53995_4367_1_57 (ec53995_4367_1_96 p) (ec53995_4367_1_173 p) (ec53995_4367_1_209 p)) (ec53995_4367_1_190 p ec53995_4367_1_56 (ec53995_4367_1_90 p) (ec53995_4367_1_166 p) (ec53995_4367_1_210 p))

private theorem ec53995_4367_1_226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_7 ec53995_4367_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_102 ec53995_4367_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p ec53995_4367_1_66 ec53995_4367_1_7 ec53995_4367_1_102 ec53995_4367_1_128 (ec53995_4367_1_215 p) (ec53995_4367_1_190 p ec53995_4367_1_71 ec53995_4367_1_7 (ec53995_4367_1_181 p) (ec53995_4367_1_205 p))

private theorem ec53995_4367_1_227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_102 ec53995_4367_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_226 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec53995_4367_1_228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_147 Bool.false (nat_lit 127) (ec53995_4367_1_222 p)

private theorem ec53995_4367_1_229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (ec53995_4367_1_96 p) ec53995_4367_1_122 → @Eq Real (ec53995_4367_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_149 ec53995_4367_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p)) (ec53995_4367_1_96 p) ec53995_4367_1_149 ec53995_4367_1_122 (ec53995_4367_1_223 p)

private theorem ec53995_4367_1_230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 895)) ec53995_4367_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_148 Bool.false (nat_lit 895) (ec53995_4367_1_227 p)

private theorem ec53995_4367_1_231 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) ec53995_4367_1_8 ec53995_4367_1_100 → @Eq Real ec53995_4367_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_153 ec53995_4367_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9) ec53995_4367_1_8 ec53995_4367_1_153 ec53995_4367_1_100 (ec53995_4367_1_224 p)

private theorem ec53995_4367_1_232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_32 p) ec53995_4367_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_158 ec53995_4367_1_123) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_32 p) ec53995_4367_1_7) (ec53995_4367_1_68 p) ec53995_4367_1_158 ec53995_4367_1_123 (ec53995_4367_1_194 p (ec53995_4367_1_32 p) ec53995_4367_1_7 ec53995_4367_1_126 ec53995_4367_1_127 (ec53995_4367_1_187 p ec53995_4367_1_67 (ec53995_4367_1_32 p) (ec53995_4367_1_178 p) (ec53995_4367_1_206 p)) (ec53995_4367_1_207 p)) (ec53995_4367_1_190 p ec53995_4367_1_63 (ec53995_4367_1_68 p) (ec53995_4367_1_177 p) (ec53995_4367_1_208 p))

private theorem ec53995_4367_1_233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_121 ec53995_4367_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_225 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53995_4367_1_80 p) (ec53995_4367_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_4367_1_12 p) (ec53995_4367_1_59 p) (ec53995_4367_1_65 p) (ec53995_4367_1_80 p) (ec53995_4367_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4367_1_51 p (ec53995_4367_1_59 p)) (ec53995_4367_1_80 p) (ec53995_4367_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4367_1_12 p) (ec53995_4367_1_59 p) (ec53995_4367_1_61 p) (ec53995_4367_1_84 p) (ec53995_4367_1_110 p) (ec53995_4367_1_23 p) (ec53995_4367_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53995_4367_1_12 p) ec53995_4367_1_18 (ec53995_4367_1_84 p) (ec53995_4367_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4367_1_84 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4367_1_59 p) (ec53995_4367_1_12 p) (ec53995_4367_1_84 p) (ec53995_4367_1_61 p) (ec53995_4367_1_110 p) (ec53995_4367_1_60 p) (ec53995_4367_1_23 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53995_4367_1_12 p) (ec53995_4367_1_84 p) ec53995_4367_1_18 (ec53995_4367_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4367_1_84 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4367_1_92 p)) (ec53995_4367_1_37 p)))

private theorem ec53995_4367_1_234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_151 ec53995_4367_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_151 ec53995_4367_1_152 Bool.false Bool.false (ec53995_4367_1_230 p)

private theorem ec53995_4367_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_150 Bool.false (nat_lit 127) (ec53995_4367_1_233 p)

private theorem ec53995_4367_1_236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4367_1_79 p) (ec53995_4367_1_32 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_88 ec53995_4367_1_125) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_197 p (ec53995_4367_1_79 p) (ec53995_4367_1_32 p) ec53995_4367_1_88 ec53995_4367_1_125 (ec53995_4367_1_187 p (nat_lit 1) (ec53995_4367_1_79 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33200)) (ec53995_4367_1_218 p)) (ec53995_4367_1_190 p ec53995_4367_1_67 (ec53995_4367_1_32 p) (ec53995_4367_1_178 p) (ec53995_4367_1_206 p))

private theorem ec53995_4367_1_237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_4367_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_115 ec53995_4367_1_105) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_4367_1_6) ec53995_4367_1_9 ec53995_4367_1_115 ec53995_4367_1_105 (ec53995_4367_1_192 p ec53995_4367_1_6 ec53995_4367_1_107 (nat_lit 6) (ec53995_4367_1_187 p ec53995_4367_1_48 ec53995_4367_1_6 (ec53995_4367_1_155 p) (ec53995_4367_1_212 p))) (ec53995_4367_1_190 p ec53995_4367_1_41 ec53995_4367_1_9 (ec53995_4367_1_143 p) (ec53995_4367_1_213 p))

private theorem ec53995_4367_1_238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_115 ec53995_4367_1_105) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_237 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec53995_4367_1_239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_79 p) (ec53995_4367_1_90 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_119 ec53995_4367_1_86) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (ec53995_4367_1_90 p) (ec53995_4367_1_79 p) ec53995_4367_1_119 ec53995_4367_1_86 (ec53995_4367_1_187 p ec53995_4367_1_56 (ec53995_4367_1_90 p) (ec53995_4367_1_166 p) (ec53995_4367_1_210 p)) (ec53995_4367_1_190 p (nat_lit 1) (ec53995_4367_1_79 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33200)) (ec53995_4367_1_218 p))

private theorem ec53995_4367_1_240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_161 ec53995_4367_1_157) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_161 ec53995_4367_1_157 Bool.false Bool.false (ec53995_4367_1_196 p ec53995_4367_1_160 Bool.false (nat_lit 127) (ec53995_4367_1_191 p ec53995_4367_1_45 (ec53995_4367_1_31 p) ec53995_4367_1_132 ec53995_4367_1_134 (ec53995_4367_1_187 p ec53995_4367_1_74 ec53995_4367_1_45 (ec53995_4367_1_182 p) (ec53995_4367_1_204 p)) (ec53995_4367_1_190 p ec53995_4367_1_77 (ec53995_4367_1_31 p) (ec53995_4367_1_184 p) (ec53995_4367_1_189 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53995_4367_1_38 (ec53995_4367_1_10 p) (ec53995_4367_1_46 p) ec53995_4367_1_201))) (ec53995_4367_1_196 p ec53995_4367_1_156 Bool.false (nat_lit 127) (ec53995_4367_1_191 p (ec53995_4367_1_31 p) (ec53995_4367_1_33 p) ec53995_4367_1_133 ec53995_4367_1_117 (ec53995_4367_1_187 p ec53995_4367_1_77 (ec53995_4367_1_31 p) (ec53995_4367_1_184 p) (ec53995_4367_1_189 p)) (ec53995_4367_1_190 p ec53995_4367_1_53 (ec53995_4367_1_33 p) (ec53995_4367_1_163 p) (ec53995_4367_1_211 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53995_4367_1_10 p) (ec53995_4367_1_12 p) (ec53995_4367_1_35 p) (ec53995_4367_1_202 p))))

private theorem ec53995_4367_1_241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_119 ec53995_4367_1_86) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_239 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53995_4367_1_76 p) (ec53995_4367_1_80 p) (ec53995_4367_1_58 p))

private theorem ec53995_4367_1_242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_141 Bool.false (nat_lit 127) (ec53995_4367_1_238 p)

private theorem ec53995_4367_1_243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_137 Bool.false (nat_lit 127) (ec53995_4367_1_241 p)

private theorem ec53995_4367_1_244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4367_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_4367_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_104 ec53995_4367_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_191 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4367_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_4367_1_6) ec53995_4367_1_104 ec53995_4367_1_116 (ec53995_4367_1_192 p ec53995_4367_1_66 ec53995_4367_1_102 (nat_lit 594) (ec53995_4367_1_215 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4367_1_188 p) ec53995_4367_1_6 ec53995_4367_1_108 (nat_lit 256) (ec53995_4367_1_190 p ec53995_4367_1_48 ec53995_4367_1_6 (ec53995_4367_1_155 p) (ec53995_4367_1_212 p)))

private theorem ec53995_4367_1_245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_104 ec53995_4367_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_244 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4367_1_246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_146 ec53995_4367_1_145) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_146 ec53995_4367_1_145 Bool.false Bool.false (ec53995_4367_1_242 p)

private theorem ec53995_4367_1_247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_176 ec53995_4367_1_179) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_176 ec53995_4367_1_179 Bool.false Bool.false (ec53995_4367_1_240 p)

private theorem ec53995_4367_1_248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 2)) ec53995_4367_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_139 Bool.false (nat_lit 2) (ec53995_4367_1_245 p)

private theorem ec53995_4367_1_249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_138 ec53995_4367_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_138 ec53995_4367_1_154 Bool.false Bool.false (ec53995_4367_1_243 p)

private theorem ec53995_4367_1_250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_149 ec53995_4367_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_229 p (ec53995_4367_1_190 p ec53995_4367_1_57 (ec53995_4367_1_96 p) (ec53995_4367_1_173 p) (ec53995_4367_1_209 p))

private theorem ec53995_4367_1_251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_66 ec53995_4367_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_95 ec53995_4367_1_101) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p ec53995_4367_1_18 ec53995_4367_1_66 ec53995_4367_1_95 ec53995_4367_1_101 (ec53995_4367_1_187 p ec53995_4367_1_0 ec53995_4367_1_18 (ec53995_4367_1_94 p) (ec53995_4367_1_217 p)) (ec53995_4367_1_190 p ec53995_4367_1_26 ec53995_4367_1_66 (ec53995_4367_1_130 p) (ec53995_4367_1_214 p))

private theorem ec53995_4367_1_252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_95 ec53995_4367_1_101) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_251 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4367_1_66 ec53995_4367_1_18 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec53995_4367_1_253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 2677)) ec53995_4367_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_135 Bool.false (nat_lit 2677) (ec53995_4367_1_252 p)

private theorem ec53995_4367_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_153 ec53995_4367_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_231 p (ec53995_4367_1_190 p ec53995_4367_1_15 ec53995_4367_1_8 (ec53995_4367_1_118 p) (ec53995_4367_1_216 p))

private theorem ec53995_4367_1_255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_153 ec53995_4367_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_254 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_4367_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_164 Bool.false (nat_lit 127) (ec53995_4367_1_255 p)

private theorem ec53995_4367_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_165 ec53995_4367_1_171) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_165 ec53995_4367_1_171 Bool.false Bool.false (ec53995_4367_1_256 p)

private theorem ec53995_4367_1_258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_151 ec53995_4367_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_234 p (ec53995_4367_1_228 p)

private theorem ec53995_4367_1_259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_103 ec53995_4367_1_136) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_220 p (ec53995_4367_1_253 p)

private theorem ec53995_4367_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_138 ec53995_4367_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_249 p (ec53995_4367_1_235 p)

private theorem ec53995_4367_1_261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_172 ec53995_4367_1_174) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_172 ec53995_4367_1_174 Bool.false Bool.false (ec53995_4367_1_260 p)

private theorem ec53995_4367_1_262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_146 ec53995_4367_1_145) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_246 p (ec53995_4367_1_248 p)

private theorem ec53995_4367_1_263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_172 ec53995_4367_1_174) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_261 p (ec53995_4367_1_258 p)

private theorem ec53995_4367_1_264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_165 ec53995_4367_1_171) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_257 p (ec53995_4367_1_262 p)

private theorem ec53995_4367_1_265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_180 ec53995_4367_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_180 ec53995_4367_1_198 Bool.false Bool.false (ec53995_4367_1_264 p)

private theorem ec53995_4367_1_266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (ec53995_4367_1_70 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p) h).1

private theorem ec53995_4367_1_267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_11 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_76 p) (ec53995_4367_1_11 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53995_4367_1_70 p)).1 (ec53995_4367_1_266 p h)

private theorem ec53995_4367_1_268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_65 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) (Nat.add ec53995_4367_1_55 ec53995_4367_1_64) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_65 p) (nat_lit 0) (ec53995_4367_1_20 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4367_1_113 p)) (ec53995_4367_1_111 p (nat_lit 1) (ec53995_4367_1_65 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4367_1_162 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4367_1_113 p) ec53995_4367_1_55 ec53995_4367_1_64 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4367_1_113 p) ec53995_4367_1_50 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4367_1_113 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_11 p) (nat_lit 0) ec53995_4367_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4367_1_113 p)) (ec53995_4367_1_109 p ec53995_4367_1_2 (ec53995_4367_1_11 p) (ec53995_4367_1_75 p) (ec53995_4367_1_112 p)) (ec53995_4367_1_267 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4367_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4367_1_11 p)) (ec53995_4367_1_65 p) ec53995_4367_1_49 ec53995_4367_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4367_1_113 p) (ec53995_4367_1_11 p) ec53995_4367_1_42 (nat_lit 2) (ec53995_4367_1_111 p ec53995_4367_1_2 (ec53995_4367_1_11 p) (ec53995_4367_1_75 p) (ec53995_4367_1_112 p))) (ec53995_4367_1_109 p (nat_lit 1) (ec53995_4367_1_65 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4367_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_4367_1_65 p) (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 0) (ec53995_4367_1_69 p))))

private theorem ec53995_4367_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (Nat.add ec53995_4367_1_199 ec53995_4367_1_200) (ec53995_4367_1_193 p ec53995_4367_1_199 ec53995_4367_1_200 Bool.true Bool.false (ec53995_4367_1_193 p ec53995_4367_1_175 ec53995_4367_1_183 Bool.true Bool.false (ec53995_4367_1_193 p ec53995_4367_1_144 ec53995_4367_1_159 Bool.true Bool.true (ec53995_4367_1_196 p ec53995_4367_1_140 Bool.true (nat_lit 127) (ec53995_4367_1_236 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53995_4367_1_76 p) (ec53995_4367_1_11 p) (ec53995_4367_1_266 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_80 p) (ec53995_4367_1_76 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53995_4367_1_59 p) (ec53995_4367_1_12 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_65 p) (ec53995_4367_1_59 p) (ec53995_4367_1_268 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4367_1_59 p) (ec53995_4367_1_65 p) (ec53995_4367_1_37 p))) (ec53995_4367_1_203 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4367_1_76 p) (ec53995_4367_1_80 p) (ec53995_4367_1_58 p)))))) (ec53995_4367_1_259 p)) (ec53995_4367_1_263 p)) (ec53995_4367_1_265 p (ec53995_4367_1_247 p (ec53995_4367_1_193 p ec53995_4367_1_170 ec53995_4367_1_168 Bool.false Bool.false (ec53995_4367_1_196 p ec53995_4367_1_169 Bool.false (nat_lit 127) (ec53995_4367_1_232 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53995_4367_1_65 p) (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 1) (ec53995_4367_1_69 p) ((by decide +kernel))).1 (ec53995_4367_1_267 p h)))) (ec53995_4367_1_196 p ec53995_4367_1_167 Bool.false (nat_lit 127) (ec53995_4367_1_250 p ((ec53995_4367_1_78 p).2.2.2.2.2.2.2.2.2.2.1 ((ec53995_4367_1_78 p).1 (ec53995_4367_1_203 p) (ec53995_4367_1_268 p h))))))))) ((by decide +kernel))

private theorem ec53995_4549_1_63 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53995_4549_1_77 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53995_4549_1_63 (nat_lit 0)

private theorem ec53995_4549_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4549_1_89 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_89

private theorem ec53995_4549_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_112 p)

private theorem ec53995_4549_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s ec53995_4549_1_103 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_177 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 36) ec53995_4549_1_103 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_90 p)

private theorem ec53995_4549_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_218 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_4549_1_225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_4549_1_233 :
    ∀ (η b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53995_4549_1_146 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η ec53995_4549_1_146) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η c) :=
  fun (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL η ec53995_4549_1_146

private theorem ec53995_4549_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec53995_4549_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110

private theorem ec53995_4549_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4549_1_89 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_4549_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53995_4549_1_252 p C f)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53995_4549_1_252 p C f)).1

private theorem ec53995_4549_1_437 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_4549_1_442 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4549_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_438 p C f) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_438 p C f) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4549_1_438 p C f)

private theorem ec53995_4549_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_110 ((by decide +kernel))).2

private theorem ec53995_4549_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_98 ((by decide +kernel))).2

private theorem ec53995_4549_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_108 ((by decide +kernel))).2

private theorem ec53995_4549_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_532 p).2.1

private theorem ec53995_4549_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_534 p).2.1

private theorem ec53995_4549_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_533 p).2.1

private theorem ec53995_4549_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_96 ((by decide +kernel))).2.2.1

private theorem ec53995_4549_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_558 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_558 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4549_1_558 p)

private theorem ec53995_4549_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_4549_1_555 p C f)

private theorem ec53995_4549_1_590 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_4549_1_214 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4549_1_128

private theorem ec53995_4549_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53995_4549_1_594 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53995_4549_1_594 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1

private theorem ec53995_4549_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_183 p (ec53995_4549_1_632 p)

private theorem ec53995_4549_1_781 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_71 ec53995_4549_1_669 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_788 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_798 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_630 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_630 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_630 p) → @LE.le Real Real.instLE (ec53995_4549_1_630 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_630 p) ec53995_4549_1_76 ((by decide +kernel))).2

private theorem ec53995_4549_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_630 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_812 p).2.1

private theorem ec53995_4549_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Real), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) b → False) → @LT.lt Real Real.instLT b (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Real), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) b → False) → (@LT.lt Real Real.instLT b (ec53995_4549_1_838 p) → False) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_77 (nat_lit 3) (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_637 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p)

private theorem ec53995_4549_1_1346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_1467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_167 (ec53995_4549_1_1406 p η C f)

private theorem ec53995_4549_1_1473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_182 (ec53995_4549_1_1406 p η C f)

private theorem ec53995_4549_1_1480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_190 (ec53995_4549_1_1406 p η C f)

private theorem ec53995_4549_1_1482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)

private theorem ec53995_4549_1_1561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781

private theorem ec53995_4549_1_1596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1583 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1583 p C f)

private theorem ec53995_4549_1_1865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)

private theorem ec53995_4549_1_1924 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4549_1_340 p C f) (ec53995_4549_1_1891 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_340 p C f) (ec53995_4549_1_1891 p η C f)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_340 p C f) (ec53995_4549_1_1891 p η C f)

private theorem ec53995_4549_1_1962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53995_4549_1_1426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000) (ec53995_4549_1_937 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_4549_1_1426 p) (ec53995_4549_1_937 p) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4549_1_586 (ec53995_4549_1_937 p) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))

private theorem ec53995_4549_1_2037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_41 (ec53995_4549_1_691 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_181 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_41 (ec53995_4549_1_838 p) (ec53995_4549_1_691 p η C f) (ec53995_4549_1_1467 p η C f)

private theorem ec53995_4549_1_2085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)

private theorem ec53995_4549_1_2123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)

private theorem ec53995_4549_1_2176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_701 (ec53995_4549_1_2159 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)

private theorem ec53995_4549_1_2177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3916628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3916628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3916628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_701 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)

private theorem ec53995_4549_1_2179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3916628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3916628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3916628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)

private theorem ec53995_4549_1_2180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3916628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3916628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3916628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_701 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)

private theorem ec53995_4549_1_2182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2178 p)

private theorem ec53995_4549_1_2212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) ec53995_4549_1_783 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_620)) (Nat.mul n ec53995_4549_1_783) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2184 p ec53995_4549_1_620 ec53995_4549_1_783

private theorem ec53995_4549_1_2237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 906773508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 906773508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 906773508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_748 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)

private theorem ec53995_4549_1_2238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 906773508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 906773508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 906773508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)

private theorem ec53995_4549_1_2239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 906773508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 906773508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 906773508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_748 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)

private theorem ec53995_4549_1_2243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_748 (ec53995_4549_1_2213 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)

private theorem ec53995_4549_1_2244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 906773508) ec53995_4549_1_748 k) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)

private theorem ec53995_4549_1_2245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2241 p)

private theorem ec53995_4549_1_2272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112873076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112873076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112873076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)

private theorem ec53995_4549_1_2273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112873076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112873076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112873076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_791 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)

private theorem ec53995_4549_1_2274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) ec53995_4549_1_620 ec53995_4549_1_847 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_620) (Nat.mul n ec53995_4549_1_847) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2246 p ec53995_4549_1_620 ec53995_4549_1_847

private theorem ec53995_4549_1_2275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112873076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112873076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112873076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_791 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)

private theorem ec53995_4549_1_2277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_791 (ec53995_4549_1_2265 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)

private theorem ec53995_4549_1_2279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2276 p)

private theorem ec53995_4549_1_2307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_169 p)) ec53995_4549_1_1308 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53995_4549_1_169 p))) (Nat.mul n ec53995_4549_1_1308) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2248 p (ec53995_4549_1_169 p) ec53995_4549_1_1308

private theorem ec53995_4549_1_2317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1597 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1597 l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1597

private theorem ec53995_4549_1_2325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) ec53995_4549_1_620 ec53995_4549_1_900 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_620) (Nat.mul n ec53995_4549_1_900) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2291 p ec53995_4549_1_620 ec53995_4549_1_900

private theorem ec53995_4549_1_2333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_169 p)) ec53995_4549_1_1360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53995_4549_1_169 p))) (Nat.mul n ec53995_4549_1_1360) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2294 p (ec53995_4549_1_169 p) ec53995_4549_1_1360

private theorem ec53995_4549_1_2351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec53995_4549_1_1840) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1840 Bool.false (nat_lit 6399)

private theorem ec53995_4549_1_2391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_576 p C f (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) (ec53995_4549_1_1596 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53995_4549_1_555 p C f) (nat_lit 10000) (ec53995_4549_1_937 p) (ec53995_4549_1_1393 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1393 p C f))) (ec53995_4549_1_1962 p)

private theorem ec53995_4549_1_2411 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (Nat.add ec53995_4549_1_428 ec53995_4549_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (nat_lit 0) (ec53995_4549_1_129 ec53995_4549_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_787) (ec53995_4549_1_788 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_787 ec53995_4549_1_428 ec53995_4549_1_587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_787 ec53995_4549_1_311 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_787) (ec53995_4549_1_798 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4549_1_146) ec53995_4549_1_214 ec53995_4549_1_300 ec53995_4549_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_787 ec53995_4549_1_146 ec53995_4549_1_207 (nat_lit 1000000) (ec53995_4549_1_788 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561)) (ec53995_4549_1_798 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4549_1_214 ec53995_4549_1_146 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4549_1_128)))

private theorem ec53995_4549_1_2418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_4549_1_214 (ec53995_4549_1_100 p) (ec53995_4549_1_343 p) ec53995_4549_1_2411

private theorem ec53995_4549_1_2419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (ec53995_4549_1_100 p) ec53995_4549_1_2411 (ec53995_4549_1_343 p)

private theorem ec53995_4549_1_2423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_225 p) (ec53995_4549_1_2419 p)

private theorem ec53995_4549_1_2424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_112 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_2419 p) (ec53995_4549_1_225 p)

private theorem ec53995_4549_1_2431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_812 p).1 ((ec53995_4549_1_534 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_637 p) (ec53995_4549_1_635 p) ((ec53995_4549_1_532 p).1 (ec53995_4549_1_2424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p))

private theorem ec53995_4549_1_2470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_701 ec53995_4549_1_660) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2177 p ec53995_4549_1_660 (ec53995_4549_1_169 p) (ec53995_4549_1_2146 p) (ec53995_4549_1_2176 p)

private theorem ec53995_4549_1_2471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_660 (ec53995_4549_1_2146 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_660 (ec53995_4549_1_169 p) (ec53995_4549_1_2146 p) (ec53995_4549_1_2176 p)

private theorem ec53995_4549_1_2472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_576 p C f (ec53995_4549_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_634 p) (ec53995_4549_1_1426 p)) (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1782 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec53995_4549_1_555 p C f) (ec53995_4549_1_634 p) (ec53995_4549_1_1426 p) (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_1067 p C f)) (ec53995_4549_1_1596 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4549_1_634 p) (ec53995_4549_1_1426 p))

private theorem ec53995_4549_1_2475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_90 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_2468 p) (ec53995_4549_1_707 p)

private theorem ec53995_4549_1_2476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_707 p) (ec53995_4549_1_2468 p)

private theorem ec53995_4549_1_2523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_748 ec53995_4549_1_717) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2237 p ec53995_4549_1_717 (ec53995_4549_1_169 p) (ec53995_4549_1_2197 p) (ec53995_4549_1_2243 p)

private theorem ec53995_4549_1_2524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_717 (ec53995_4549_1_2197 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_717 (ec53995_4549_1_169 p) (ec53995_4549_1_2197 p) (ec53995_4549_1_2243 p)

private theorem ec53995_4549_1_2525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_169 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_748 ec53995_4549_1_717) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2239 p ec53995_4549_1_717 (ec53995_4549_1_169 p) (ec53995_4549_1_2197 p) (ec53995_4549_1_2243 p)

private theorem ec53995_4549_1_2536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_758 (ec53995_4549_1_2225 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_758 (ec53995_4549_1_169 p) (ec53995_4549_1_2225 p) (ec53995_4549_1_2277 p)

private theorem ec53995_4549_1_2537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_169 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_791 ec53995_4549_1_758) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2273 p ec53995_4549_1_758 (ec53995_4549_1_169 p) (ec53995_4549_1_2225 p) (ec53995_4549_1_2277 p)

private theorem ec53995_4549_1_2538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_791 ec53995_4549_1_758) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2275 p ec53995_4549_1_758 (ec53995_4549_1_169 p) (ec53995_4549_1_2225 p) (ec53995_4549_1_2277 p)

private theorem ec53995_4549_1_2547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_626 (ec53995_4549_1_2119 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_626 ec53995_4549_1_66 (ec53995_4549_1_2119 p) (ec53995_4549_1_2471 p)

private theorem ec53995_4549_1_2555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27524823060985877052395094016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27524823060985877052395094016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27524823060985877052395094016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)

private theorem ec53995_4549_1_2564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2563 p η C f)

private theorem ec53995_4549_1_2580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).1 (ec53995_4549_1_2475 p) ((ec53995_4549_1_533 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).2.2.2.2.2.2.2.2.2.2.1 (ec53995_4549_1_2580 p)

private theorem ec53995_4549_1_2582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_937 p) ec53995_4549_1_1420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53995_4549_1_937 p)) (Nat.mul n ec53995_4549_1_1420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2577 p η C f (ec53995_4549_1_937 p) ec53995_4549_1_1420

private theorem ec53995_4549_1_2583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_112 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) (ec53995_4549_1_112 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_958 p (ec53995_4549_1_112 p) (ec53995_4549_1_2580 p)

private theorem ec53995_4549_1_2586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_681 (ec53995_4549_1_2156 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_681 (ec53995_4549_1_671 p) (ec53995_4549_1_2156 p) (ec53995_4549_1_2524 p)

private theorem ec53995_4549_1_2590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_583 (ec53995_4549_1_2060 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_583 (ec53995_4549_1_668 p) (ec53995_4549_1_2060 p) (ec53995_4549_1_2547 p)

private theorem ec53995_4549_1_2593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_728 (ec53995_4549_1_2198 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_728 (ec53995_4549_1_671 p) (ec53995_4549_1_2198 p) (ec53995_4549_1_2536 p)

private theorem ec53995_4549_1_2596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_650 (ec53995_4549_1_2127 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_650 (ec53995_4549_1_665 p) (ec53995_4549_1_2127 p) (ec53995_4549_1_2586 p)

private theorem ec53995_4549_1_2597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_569 (ec53995_4549_1_1982 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_569 (ec53995_4549_1_667 p) (ec53995_4549_1_1982 p) (ec53995_4549_1_2590 p)

private theorem ec53995_4549_1_2603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_685 (ec53995_4549_1_2157 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_685 (ec53995_4549_1_665 p) (ec53995_4549_1_2157 p) (ec53995_4549_1_2593 p)

private theorem ec53995_4549_1_2609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_504 (ec53995_4549_1_1919 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_504 (ec53995_4549_1_208 p) (ec53995_4549_1_1919 p) (ec53995_4549_1_2597 p)

private theorem ec53995_4549_1_2611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_618 (ec53995_4549_1_2087 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_618 (ec53995_4549_1_208 p) (ec53995_4549_1_2087 p) (ec53995_4549_1_2596 p)

private theorem ec53995_4549_1_2613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_443 ec53995_4549_1_1671 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_443 (ec53995_4549_1_965 p) ec53995_4549_1_1671 (ec53995_4549_1_2609 p)

private theorem ec53995_4549_1_2614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_657 (ec53995_4549_1_2143 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_657 (ec53995_4549_1_208 p) (ec53995_4549_1_2143 p) (ec53995_4549_1_2603 p)

private theorem ec53995_4549_1_2616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_604 (ec53995_4549_1_2048 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_604 ec53995_4549_1_338 (ec53995_4549_1_2048 p) (ec53995_4549_1_2611 p)

private theorem ec53995_4549_1_2617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_412 ec53995_4549_1_1511 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_412 ec53995_4549_1_338 ec53995_4549_1_1511 (ec53995_4549_1_2613 p)

private theorem ec53995_4549_1_2619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_259 ec53995_4549_1_1357 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_259 ec53995_4549_1_64 ec53995_4549_1_1357 (ec53995_4549_1_2617 p)

private theorem ec53995_4549_1_2620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_617 (ec53995_4549_1_2114 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_617 ec53995_4549_1_338 (ec53995_4549_1_2114 p) (ec53995_4549_1_2614 p)

private theorem ec53995_4549_1_2623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_561 (ec53995_4549_1_2002 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_561 ec53995_4549_1_64 (ec53995_4549_1_2002 p) (ec53995_4549_1_2616 p)

private theorem ec53995_4549_1_2625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_205 ec53995_4549_1_1116 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_205 ec53995_4549_1_67 ec53995_4549_1_1116 (ec53995_4549_1_2619 p)

private theorem ec53995_4549_1_2628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_514 (ec53995_4549_1_1956 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_514 ec53995_4549_1_67 (ec53995_4549_1_1956 p) (ec53995_4549_1_2623 p)

private theorem ec53995_4549_1_2629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_606 (ec53995_4549_1_2075 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_606 ec53995_4549_1_64 (ec53995_4549_1_2075 p) (ec53995_4549_1_2620 p)

private theorem ec53995_4549_1_2630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_81 ec53995_4549_1_612 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_81 ec53995_4549_1_620 ec53995_4549_1_612 (ec53995_4549_1_2625 p)

private theorem ec53995_4549_1_2631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_701 ec53995_4549_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2180 p ec53995_4549_1_81 ec53995_4549_1_620 ec53995_4549_1_612 (ec53995_4549_1_2625 p)

private theorem ec53995_4549_1_2634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_887 (ec53995_4549_1_2552 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_887 (ec53995_4549_1_638 p) (ec53995_4549_1_2552 p η C f) (ec53995_4549_1_2561 p η C f)

private theorem ec53995_4549_1_2635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_881 (ec53995_4549_1_2551 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_881 (ec53995_4549_1_638 p) (ec53995_4549_1_2551 p η C f) (ec53995_4549_1_2556 p η C f)

private theorem ec53995_4549_1_2636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) ec53995_4549_1_57 ec53995_4549_1_387 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2179 p ec53995_4549_1_57 ec53995_4549_1_68 ec53995_4549_1_387 (ec53995_4549_1_2630 p)

private theorem ec53995_4549_1_2638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_481 (ec53995_4549_1_1901 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_481 ec53995_4549_1_68 (ec53995_4549_1_1901 p) (ec53995_4549_1_2628 p)

private theorem ec53995_4549_1_2639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_571 (ec53995_4549_1_2043 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_571 ec53995_4549_1_67 (ec53995_4549_1_2043 p) (ec53995_4549_1_2629 p)

private theorem ec53995_4549_1_2642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_391 (ec53995_4549_1_1827 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_391 ec53995_4549_1_66 (ec53995_4549_1_1827 p) (ec53995_4549_1_2638 p)

private theorem ec53995_4549_1_2645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 4473599)) ec53995_4549_1_1726) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1726 Bool.false (nat_lit 4473599) (ec53995_4549_1_2247 p (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_1194 ec53995_4549_1_1309 (ec53995_4549_1_2239 p ec53995_4549_1_618 (ec53995_4549_1_208 p) (ec53995_4549_1_2087 p) (ec53995_4549_1_2596 p)) (ec53995_4549_1_2523 p) (ec53995_4549_1_2423 p))

private theorem ec53995_4549_1_2646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_521 (ec53995_4549_1_1999 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_521 ec53995_4549_1_68 (ec53995_4549_1_1999 p) (ec53995_4549_1_2639 p)

private theorem ec53995_4549_1_2648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_260 (ec53995_4549_1_1637 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_260 (ec53995_4549_1_676 p) (ec53995_4549_1_1637 p) (ec53995_4549_1_2642 p)

private theorem ec53995_4549_1_2652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_483 (ec53995_4549_1_1957 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_483 ec53995_4549_1_66 (ec53995_4549_1_1957 p) (ec53995_4549_1_2646 p)

private theorem ec53995_4549_1_2654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_153 (ec53995_4549_1_1189 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_153 (ec53995_4549_1_877 p) (ec53995_4549_1_1189 p) (ec53995_4549_1_2648 p)

private theorem ec53995_4549_1_2658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_748 ec53995_4549_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2239 p ec53995_4549_1_116 ec53995_4549_1_620 (ec53995_4549_1_656 p) (ec53995_4549_1_2654 p)

private theorem ec53995_4549_1_2659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p)) ec53995_4549_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_748 ec53995_4549_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2237 p ec53995_4549_1_116 ec53995_4549_1_620 (ec53995_4549_1_656 p) (ec53995_4549_1_2654 p)

private theorem ec53995_4549_1_2660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_116 (ec53995_4549_1_656 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_116 ec53995_4549_1_620 (ec53995_4549_1_656 p) (ec53995_4549_1_2654 p)

private theorem ec53995_4549_1_2661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_359 (ec53995_4549_1_1831 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_359 (ec53995_4549_1_668 p) (ec53995_4549_1_1831 p) (ec53995_4549_1_2652 p)

private theorem ec53995_4549_1_2665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 906773508) ec53995_4549_1_748 (ec53995_4549_1_2213 p) ec53995_4549_1_22 ec53995_4549_1_389 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2238 p ec53995_4549_1_22 (ec53995_4549_1_157 p) ec53995_4549_1_389 (ec53995_4549_1_2660 p)

private theorem ec53995_4549_1_2667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_302 (ec53995_4549_1_1639 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_302 (ec53995_4549_1_676 p) (ec53995_4549_1_1639 p) (ec53995_4549_1_2661 p)

private theorem ec53995_4549_1_2671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_160 (ec53995_4549_1_1196 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_160 (ec53995_4549_1_877 p) (ec53995_4549_1_1196 p) (ec53995_4549_1_2667 p)

private theorem ec53995_4549_1_2673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_873 (ec53995_4549_1_2546 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_873 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2546 p η C f) (ec53995_4549_1_2635 p η C f)

private theorem ec53995_4549_1_2674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_854 (ec53995_4549_1_2545 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_854 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2545 p η C f) (ec53995_4549_1_2634 p η C f)

private theorem ec53995_4549_1_2675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 4473599)) ec53995_4549_1_1680) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1680 Bool.false (nat_lit 4473599) (ec53995_4549_1_2247 p ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_1159 ec53995_4549_1_1195 (ec53995_4549_1_2239 p ec53995_4549_1_604 ec53995_4549_1_338 (ec53995_4549_1_2048 p) (ec53995_4549_1_2611 p)) (ec53995_4549_1_2237 p ec53995_4549_1_618 (ec53995_4549_1_208 p) (ec53995_4549_1_2087 p) (ec53995_4549_1_2596 p)) (ec53995_4549_1_2418 p))

private theorem ec53995_4549_1_2679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_1622 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1548 ec53995_4549_1_1622) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1548 ec53995_4549_1_1622 Bool.false Bool.false (ec53995_4549_1_2183 p ec53995_4549_1_1530 Bool.false (nat_lit 19199) (ec53995_4549_1_2188 p ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_891 ec53995_4549_1_985 (ec53995_4549_1_2180 p ec53995_4549_1_412 ec53995_4549_1_338 ec53995_4549_1_1511 (ec53995_4549_1_2613 p)) (ec53995_4549_1_2177 p ec53995_4549_1_504 (ec53995_4549_1_208 p) (ec53995_4549_1_1919 p) (ec53995_4549_1_2597 p)) (ec53995_4549_1_2418 p)))

private theorem ec53995_4549_1_2680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1485 → @LT.lt Real Real.instLT (ec53995_4549_1_673 p) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1532 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2566 p η C f (ec53995_4549_1_673 p) (ec53995_4549_1_838 p) ec53995_4549_1_1532 ec53995_4549_1_1485 (ec53995_4549_1_2573 p η C f (ec53995_4549_1_638 p) ec53995_4549_1_1514 (nat_lit 8) (ec53995_4549_1_2564 p η C f ec53995_4549_1_887 (ec53995_4549_1_638 p) (ec53995_4549_1_2552 p η C f) (ec53995_4549_1_2561 p η C f)))

private theorem ec53995_4549_1_2681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_791 ec53995_4549_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2273 p ec53995_4549_1_101 ec53995_4549_1_620 (ec53995_4549_1_640 p) (ec53995_4549_1_2671 p)

private theorem ec53995_4549_1_2682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_101 (ec53995_4549_1_640 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_101 ec53995_4549_1_620 (ec53995_4549_1_640 p) (ec53995_4549_1_2671 p)

private theorem ec53995_4549_1_2683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) ec53995_4549_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_791 ec53995_4549_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2275 p ec53995_4549_1_101 ec53995_4549_1_620 (ec53995_4549_1_640 p) (ec53995_4549_1_2671 p)

private theorem ec53995_4549_1_2684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add (nat_lit 0) ec53995_4549_1_786) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2249 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_786 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2241 p)) (ec53995_4549_1_2237 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 906773508)) (ec53995_4549_1_2665 p))

private theorem ec53995_4549_1_2685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add (nat_lit 0) ec53995_4549_1_786) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2684 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_2686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec53995_4549_1_1660) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1660 Bool.false (nat_lit 6399) (ec53995_4549_1_2250 p (ec53995_4549_1_317 p) (ec53995_4549_1_676 p) ec53995_4549_1_1341 ec53995_4549_1_939 (ec53995_4549_1_2307 p (nat_lit 200) (ec53995_4549_1_2525 p)) (ec53995_4549_1_2237 p ec53995_4549_1_260 (ec53995_4549_1_676 p) (ec53995_4549_1_1637 p) (ec53995_4549_1_2642 p)) (ec53995_4549_1_545 p))

private theorem ec53995_4549_1_2689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) ec53995_4549_1_654 ec53995_4549_1_890 → @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_834 ec53995_4549_1_890) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2249 p ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_834 ec53995_4549_1_890 (ec53995_4549_1_2248 p ec53995_4549_1_146 ec53995_4549_1_794 (nat_lit 69) (ec53995_4549_1_2239 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 906773508)) (ec53995_4549_1_2665 p)))

private theorem ec53995_4549_1_2707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_965 p) ec53995_4549_1_659)) (Nat.add ec53995_4549_1_938 ec53995_4549_1_822) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2182 p (ec53995_4549_1_965 p) ec53995_4549_1_659 ec53995_4549_1_938 ec53995_4549_1_822 (ec53995_4549_1_2180 p ec53995_4549_1_443 (ec53995_4549_1_965 p) ec53995_4549_1_1671 (ec53995_4549_1_2609 p)) (ec53995_4549_1_2212 p (nat_lit 14) (ec53995_4549_1_2631 p))

private theorem ec53995_4549_1_2708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1211 ec53995_4549_1_1248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2282 p ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_1211 ec53995_4549_1_1248 (ec53995_4549_1_2273 p ec53995_4549_1_617 ec53995_4549_1_338 (ec53995_4549_1_2114 p) (ec53995_4549_1_2614 p)) (ec53995_4549_1_2275 p ec53995_4549_1_657 (ec53995_4549_1_208 p) (ec53995_4549_1_2143 p) (ec53995_4549_1_2603 p)) (ec53995_4549_1_2418 p)

private theorem ec53995_4549_1_2710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1749 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1699 ec53995_4549_1_1749) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1699 ec53995_4549_1_1749 Bool.false Bool.false (ec53995_4549_1_2675 p)

private theorem ec53995_4549_1_2712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 61481276)) ec53995_4549_1_829) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_829 Bool.true (nat_lit 61481276) (ec53995_4549_1_2685 p)

private theorem ec53995_4549_1_2713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) ec53995_4549_1_36 ec53995_4549_1_367 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2272 p ec53995_4549_1_36 (ec53995_4549_1_157 p) ec53995_4549_1_367 (ec53995_4549_1_2682 p)

private theorem ec53995_4549_1_2714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_791 ec53995_4549_1_36) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2273 p ec53995_4549_1_36 (ec53995_4549_1_157 p) ec53995_4549_1_367 (ec53995_4549_1_2682 p)

private theorem ec53995_4549_1_2715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (ec53995_4549_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_791 ec53995_4549_1_36) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2275 p ec53995_4549_1_36 (ec53995_4549_1_157 p) ec53995_4549_1_367 (ec53995_4549_1_2682 p)

private theorem ec53995_4549_1_2716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_169 p) ec53995_4549_1_641) (Nat.add ec53995_4549_1_1309 ec53995_4549_1_901) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2241 p) (ec53995_4549_1_169 p) ec53995_4549_1_641 ec53995_4549_1_1309 ec53995_4549_1_901 (ec53995_4549_1_2523 p) (ec53995_4549_1_2274 p (nat_lit 3) (ec53995_4549_1_2659 p))

private theorem ec53995_4549_1_2718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53995_4549_1_620) (Nat.mul (nat_lit 3) ec53995_4549_1_900) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2325 p (nat_lit 3) (ec53995_4549_1_2683 p)

private theorem ec53995_4549_1_2719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4549_1_620)) (Nat.mul (nat_lit 594) ec53995_4549_1_909) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2294 p ec53995_4549_1_620 ec53995_4549_1_909 (nat_lit 594) (ec53995_4549_1_2681 p)

private theorem ec53995_4549_1_2720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_4549_1_620) (Nat.mul (nat_lit 100) ec53995_4549_1_900) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2325 p (nat_lit 100) (ec53995_4549_1_2683 p)

private theorem ec53995_4549_1_2721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) ec53995_4549_1_67 ec53995_4549_1_1164 → @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_909 ec53995_4549_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2287 p ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_909 ec53995_4549_1_1164 (ec53995_4549_1_2681 p)

private theorem ec53995_4549_1_2724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1560 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1689 ec53995_4549_1_1560) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1689 ec53995_4549_1_1560 Bool.false Bool.false (ec53995_4549_1_2686 p)

private theorem ec53995_4549_1_2734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 556799)) ec53995_4549_1_1725) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1725 Bool.false (nat_lit 556799) (ec53995_4549_1_2708 p)

private theorem ec53995_4549_1_2736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_668 p) (ec53995_4549_1_298 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1024 ec53995_4549_1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2276 p) (ec53995_4549_1_668 p) (ec53995_4549_1_298 p) ec53995_4549_1_1024 ec53995_4549_1_1382 (ec53995_4549_1_2273 p ec53995_4549_1_359 (ec53995_4549_1_668 p) (ec53995_4549_1_1831 p) (ec53995_4549_1_2652 p)) (ec53995_4549_1_2291 p (ec53995_4549_1_169 p) ec53995_4549_1_1349 (nat_lit 4) (ec53995_4549_1_2538 p))

private theorem ec53995_4549_1_2739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1024 ec53995_4549_1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2736 p (ec53995_4549_1_546 p)

private theorem ec53995_4549_1_2745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_791 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2273 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112873076)) (ec53995_4549_1_2713 p)

private theorem ec53995_4549_1_2746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_791 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2275 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112873076)) (ec53995_4549_1_2713 p)

private theorem ec53995_4549_1_2747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1498 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_875 ec53995_4549_1_1498) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_875 ec53995_4549_1_1498 Bool.true Bool.true (ec53995_4549_1_2712 p)

private theorem ec53995_4549_1_2749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_783 ec53995_4549_1_832) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2189 p ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_783 ec53995_4549_1_832 (ec53995_4549_1_2631 p) (ec53995_4549_1_2177 p ec53995_4549_1_205 ec53995_4549_1_67 ec53995_4549_1_1116 (ec53995_4549_1_2619 p))

private theorem ec53995_4549_1_2750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_783 ec53995_4549_1_832) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2749 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_4549_1_2751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_676 p)) ec53995_4549_1_991 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_852 ec53995_4549_1_991) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2279 p (ec53995_4549_1_157 p) (ec53995_4549_1_676 p) ec53995_4549_1_852 ec53995_4549_1_991 (ec53995_4549_1_2714 p)

private theorem ec53995_4549_1_2752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) ec53995_4549_1_139 ec53995_4549_1_1212 → @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_929 ec53995_4549_1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2282 p ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_929 ec53995_4549_1_1212 (ec53995_4549_1_2719 p)

private theorem ec53995_4549_1_2765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_982 ec53995_4549_1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2250 p ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_982 ec53995_4549_1_1149 (ec53995_4549_1_2239 p ec53995_4549_1_391 ec53995_4549_1_66 (ec53995_4549_1_1827 p) (ec53995_4549_1_2638 p)) (ec53995_4549_1_2237 p ec53995_4549_1_604 ec53995_4549_1_338 (ec53995_4549_1_2048 p) (ec53995_4549_1_2611 p))

private theorem ec53995_4549_1_2766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_982 ec53995_4549_1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2765 p ec53995_4549_1_590

private theorem ec53995_4549_1_2767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_883 ec53995_4549_1_744) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2189 p ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_883 ec53995_4549_1_744 (ec53995_4549_1_2184 p ec53995_4549_1_64 ec53995_4549_1_857 (nat_lit 6) (ec53995_4549_1_2180 p ec53995_4549_1_259 ec53995_4549_1_64 ec53995_4549_1_1357 (ec53995_4549_1_2617 p))) (ec53995_4549_1_2177 p ec53995_4549_1_57 ec53995_4549_1_68 ec53995_4549_1_387 (ec53995_4549_1_2630 p))

private theorem ec53995_4549_1_2768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_883 ec53995_4549_1_744) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2767 p ec53995_4549_1_218

private theorem ec53995_4549_1_2771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_825 ec53995_4549_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2188 p ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_825 ec53995_4549_1_898 (ec53995_4549_1_2212 p (nat_lit 594) (ec53995_4549_1_2631 p)) (ec53995_4549_1_2185 p ec53995_4549_1_64 ec53995_4549_1_860 (nat_lit 256) (ec53995_4549_1_2177 p ec53995_4549_1_259 ec53995_4549_1_64 ec53995_4549_1_1357 (ec53995_4549_1_2617 p)))

private theorem ec53995_4549_1_2772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1710) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1710 Bool.false (nat_lit 799) (ec53995_4549_1_2739 p)

private theorem ec53995_4549_1_2773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_676 p) (ec53995_4549_1_317 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1388 ec53995_4549_1_986) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2287 p (ec53995_4549_1_317 p) (ec53995_4549_1_676 p) ec53995_4549_1_1388 ec53995_4549_1_986 (ec53995_4549_1_2333 p (nat_lit 200) (ec53995_4549_1_2537 p)) (ec53995_4549_1_2275 p ec53995_4549_1_302 (ec53995_4549_1_676 p) (ec53995_4549_1_1639 p) (ec53995_4549_1_2661 p))

private theorem ec53995_4549_1_2774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_825 ec53995_4549_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2771 p ec53995_4549_1_442

private theorem ec53995_4549_1_2775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.mul (Nat.succ (nat_lit 115199)) ec53995_4549_1_1417) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2183 p ec53995_4549_1_1417 Bool.false (nat_lit 115199) (ec53995_4549_1_2750 p)

private theorem ec53995_4549_1_2776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1388 ec53995_4549_1_986) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2773 p (ec53995_4549_1_545 p)

private theorem ec53995_4549_1_2777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_4549_1_146)) (Nat.mul (nat_lit 69) ec53995_4549_1_820) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2294 p ec53995_4549_1_146 ec53995_4549_1_820 (nat_lit 69) (ec53995_4549_1_2745 p)

private theorem ec53995_4549_1_2782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_1790 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1745 ec53995_4549_1_1790) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1745 ec53995_4549_1_1790 Bool.false Bool.false (ec53995_4549_1_2734 p)

private theorem ec53995_4549_1_2788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1746 ec53995_4549_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1746 ec53995_4549_1_1784 Bool.false Bool.false (ec53995_4549_1_2251 p ec53995_4549_1_1724 Bool.false (nat_lit 6399) (ec53995_4549_1_2250 p (ec53995_4549_1_671 p) (ec53995_4549_1_665 p) ec53995_4549_1_1257 ec53995_4549_1_1228 (ec53995_4549_1_2239 p ec53995_4549_1_681 (ec53995_4549_1_671 p) (ec53995_4549_1_2156 p) (ec53995_4549_1_2524 p)) (ec53995_4549_1_2237 p ec53995_4549_1_650 (ec53995_4549_1_665 p) (ec53995_4549_1_2127 p) (ec53995_4549_1_2586 p)) (ec53995_4549_1_1238 p))) (ec53995_4549_1_2251 p ec53995_4549_1_1770 Bool.false (nat_lit 6399) (ec53995_4549_1_2250 p (ec53995_4549_1_286 p) (ec53995_4549_1_671 p) ec53995_4549_1_1337 ec53995_4549_1_1268 (ec53995_4549_1_2307 p (nat_lit 500) (ec53995_4549_1_2525 p)) (ec53995_4549_1_2237 p ec53995_4549_1_681 (ec53995_4549_1_671 p) (ec53995_4549_1_2156 p) (ec53995_4549_1_2524 p)) (ec53995_4549_1_543 p)))

private theorem ec53995_4549_1_2798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_862 ec53995_4549_1_760) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2182 p ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_862 ec53995_4549_1_760 (ec53995_4549_1_2184 p ec53995_4549_1_67 ec53995_4549_1_827 (nat_lit 6) (ec53995_4549_1_2180 p ec53995_4549_1_205 ec53995_4549_1_67 ec53995_4549_1_1116 (ec53995_4549_1_2619 p))) (ec53995_4549_1_2180 p ec53995_4549_1_57 ec53995_4549_1_68 ec53995_4549_1_387 (ec53995_4549_1_2630 p))

private theorem ec53995_4549_1_2799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec53995_4549_1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2183 p ec53995_4549_1_1446 Bool.false (nat_lit 19199) (ec53995_4549_1_2768 p)

private theorem ec53995_4549_1_2800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_638 p) ec53995_4549_1_1522 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)) (Nat.add ec53995_4549_1_1506 ec53995_4549_1_1522) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2572 p η C f (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p) ec53995_4549_1_1506 ec53995_4549_1_1522 (ec53995_4549_1_2560 p η C f ec53995_4549_1_873 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2546 p η C f) (ec53995_4549_1_2635 p η C f))

private theorem ec53995_4549_1_2801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_638 p) ec53995_4549_1_1517 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)) (Nat.add ec53995_4549_1_1510 ec53995_4549_1_1517) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2576 p η C f (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p) ec53995_4549_1_1510 ec53995_4549_1_1517 (ec53995_4549_1_2557 p η C f ec53995_4549_1_854 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2545 p η C f) (ec53995_4549_1_2634 p η C f))

private theorem ec53995_4549_1_2802 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 4473599)) ec53995_4549_1_1609) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1609 Bool.false (nat_lit 4473599) (ec53995_4549_1_2766 p)

private theorem ec53995_4549_1_2803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1142 ec53995_4549_1_1027) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2250 p ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_1142 ec53995_4549_1_1027 (ec53995_4549_1_2248 p ec53995_4549_1_64 ec53995_4549_1_1102 (nat_lit 6) (ec53995_4549_1_2239 p ec53995_4549_1_561 ec53995_4549_1_64 (ec53995_4549_1_2002 p) (ec53995_4549_1_2616 p))) (ec53995_4549_1_2237 p ec53995_4549_1_481 ec53995_4549_1_68 (ec53995_4549_1_1901 p) (ec53995_4549_1_2628 p))

private theorem ec53995_4549_1_2804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1142 ec53995_4549_1_1027) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2803 p ec53995_4549_1_218

private theorem ec53995_4549_1_2805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.mul (Nat.succ (nat_lit 449)) ec53995_4549_1_1469) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2183 p ec53995_4549_1_1469 Bool.false (nat_lit 449) (ec53995_4549_1_2774 p)

private theorem ec53995_4549_1_2806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1223 ec53995_4549_1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2247 p (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) ec53995_4549_1_1223 ec53995_4549_1_814 (ec53995_4549_1_2239 p ec53995_4549_1_650 (ec53995_4549_1_665 p) (ec53995_4549_1_2127 p) (ec53995_4549_1_2586 p)) (ec53995_4549_1_2237 p ec53995_4549_1_22 (ec53995_4549_1_157 p) ec53995_4549_1_389 (ec53995_4549_1_2660 p))

private theorem ec53995_4549_1_2807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add (nat_lit 0) ec53995_4549_1_833) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2288 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_833 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2276 p)) (ec53995_4549_1_2746 p)

private theorem ec53995_4549_1_2808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add (nat_lit 0) ec53995_4549_1_833) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2807 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_2809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1706) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1706 Bool.false (nat_lit 799) (ec53995_4549_1_2776 p)

private theorem ec53995_4549_1_2810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_2086 p η C f) ec53995_4549_1_1705 → @Eq Real (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2086 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1505 ec53995_4549_1_1705) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2086 p η C f) ec53995_4549_1_1505 ec53995_4549_1_1705 (ec53995_4549_1_2564 p η C f ec53995_4549_1_854 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2545 p η C f) (ec53995_4549_1_2634 p η C f))

private theorem ec53995_4549_1_2811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_2086 p η C f) ec53995_4549_1_1708 → @Eq Real (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2086 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1501 ec53995_4549_1_1708) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2086 p η C f) ec53995_4549_1_1501 ec53995_4549_1_1708 (ec53995_4549_1_2558 p η C f ec53995_4549_1_873 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2546 p η C f) (ec53995_4549_1_2635 p η C f))

private theorem ec53995_4549_1_2812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_2039 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1453 ec53995_4549_1_2039) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1453 ec53995_4549_1_2039 Bool.false Bool.false (ec53995_4549_1_2775 p)

private theorem ec53995_4549_1_2813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) ec53995_4549_1_654 ec53995_4549_1_941 → @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_865 ec53995_4549_1_941) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2288 p ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_865 ec53995_4549_1_941 (ec53995_4549_1_2777 p)

private theorem ec53995_4549_1_2819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2178 p) ec53995_4549_1_66 ec53995_4549_1_1092 → @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1422 ec53995_4549_1_1092) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2189 p ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_1422 ec53995_4549_1_1092 (ec53995_4549_1_2798 p)

private theorem ec53995_4549_1_2827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 4473599)) ec53995_4549_1_1617) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1617 Bool.false (nat_lit 4473599) (ec53995_4549_1_2804 p)

private theorem ec53995_4549_1_2828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_1668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1499 ec53995_4549_1_1668) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1499 ec53995_4549_1_1668 Bool.false Bool.true (ec53995_4549_1_2805 p)

private theorem ec53995_4549_1_2829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_1976 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1466 ec53995_4549_1_1976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1466 ec53995_4549_1_1976 Bool.false Bool.false (ec53995_4549_1_2799 p)

private theorem ec53995_4549_1_2830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1091 ec53995_4549_1_1015) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2245 p ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_1091 ec53995_4549_1_1015 (ec53995_4549_1_2248 p ec53995_4549_1_67 ec53995_4549_1_1041 (nat_lit 6) (ec53995_4549_1_2239 p ec53995_4549_1_514 ec53995_4549_1_67 (ec53995_4549_1_1956 p) (ec53995_4549_1_2623 p))) (ec53995_4549_1_2239 p ec53995_4549_1_481 ec53995_4549_1_68 (ec53995_4549_1_1901 p) (ec53995_4549_1_2628 p))

private theorem ec53995_4549_1_2831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1623 ec53995_4549_1_1850) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1623 ec53995_4549_1_1850 Bool.false Bool.false (ec53995_4549_1_2802 p)

private theorem ec53995_4549_1_2832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 7652168)) ec53995_4549_1_859) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_859 Bool.true (nat_lit 7652168) (ec53995_4549_1_2808 p)

private theorem ec53995_4549_1_2833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2073 ec53995_4549_1_2000) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2073 ec53995_4549_1_2000 Bool.false Bool.false (ec53995_4549_1_2788 p)

private theorem ec53995_4549_1_2840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_1599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1717 ec53995_4549_1_1599) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1717 ec53995_4549_1_1599 Bool.false Bool.false (ec53995_4549_1_2809 p)

private theorem ec53995_4549_1_2853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1048 ec53995_4549_1_1221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2287 p ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_1048 ec53995_4549_1_1221 (ec53995_4549_1_2273 p ec53995_4549_1_483 ec53995_4549_1_66 (ec53995_4549_1_1957 p) (ec53995_4549_1_2646 p)) (ec53995_4549_1_2275 p ec53995_4549_1_617 ec53995_4549_1_338 (ec53995_4549_1_2114 p) (ec53995_4549_1_2614 p))

private theorem ec53995_4549_1_2854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_742 ec53995_4549_1_821) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2187 p ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_742 ec53995_4549_1_821 (ec53995_4549_1_2184 p ec53995_4549_1_146 ec53995_4549_1_735 (nat_lit 69) (ec53995_4549_1_2180 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3916628)) (ec53995_4549_1_2636 p))) (ec53995_4549_1_2185 p ec53995_4549_1_620 ec53995_4549_1_789 (nat_lit 100) (ec53995_4549_1_2177 p ec53995_4549_1_81 ec53995_4549_1_620 ec53995_4549_1_612 (ec53995_4549_1_2625 p)))

private theorem ec53995_4549_1_2855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_742 ec53995_4549_1_821) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2854 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_4549_1_2856 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1048 ec53995_4549_1_1221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2853 p ec53995_4549_1_590

private theorem ec53995_4549_1_2857 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_818) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_818 (ec53995_4549_1_838 p) (ec53995_4549_1_2541 p η C f) (ec53995_4549_1_2674 p η C f)

private theorem ec53995_4549_1_2858 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_818) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_818 (ec53995_4549_1_838 p) (ec53995_4549_1_2541 p η C f) (ec53995_4549_1_2674 p η C f)

private theorem ec53995_4549_1_2859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_831 (ec53995_4549_1_2542 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_831 (ec53995_4549_1_838 p) (ec53995_4549_1_2542 p η C f) (ec53995_4549_1_2673 p η C f)

private theorem ec53995_4549_1_2860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_818 (ec53995_4549_1_2541 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_818 (ec53995_4549_1_838 p) (ec53995_4549_1_2541 p η C f) (ec53995_4549_1_2674 p η C f)

private theorem ec53995_4549_1_2861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_831) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_831 (ec53995_4549_1_838 p) (ec53995_4549_1_2542 p η C f) (ec53995_4549_1_2673 p η C f)

private theorem ec53995_4549_1_2862 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_831) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_831 (ec53995_4549_1_838 p) (ec53995_4549_1_2542 p η C f) (ec53995_4549_1_2673 p η C f)

private theorem ec53995_4549_1_2864 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1699 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1638 ec53995_4549_1_1699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1638 ec53995_4549_1_1699 Bool.false Bool.false (ec53995_4549_1_2827 p)

private theorem ec53995_4549_1_2865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1223 ec53995_4549_1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2806 p (ec53995_4549_1_2476 p)

private theorem ec53995_4549_1_2872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) ec53995_4549_1_66 ec53995_4549_1_990 → @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1602 ec53995_4549_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2250 p ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_1602 ec53995_4549_1_990 (ec53995_4549_1_2830 p)

private theorem ec53995_4549_1_2877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2021 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_921 ec53995_4549_1_2021) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_921 ec53995_4549_1_2021 Bool.true Bool.true (ec53995_4549_1_2832 p)

private theorem ec53995_4549_1_2882 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.mul (Nat.succ (nat_lit 3852)) ec53995_4549_1_1384) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2183 p ec53995_4549_1_1384 Bool.true (nat_lit 3852) (ec53995_4549_1_2855 p)

private theorem ec53995_4549_1_2894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 556799)) ec53995_4549_1_1662) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1662 Bool.false (nat_lit 556799) (ec53995_4549_1_2856 p)

private theorem ec53995_4549_1_2895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1224 ec53995_4549_1_1104) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2287 p ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_1224 ec53995_4549_1_1104 (ec53995_4549_1_2294 p ec53995_4549_1_64 ec53995_4549_1_1180 (nat_lit 6) (ec53995_4549_1_2273 p ec53995_4549_1_606 ec53995_4549_1_64 (ec53995_4549_1_2075 p) (ec53995_4549_1_2620 p))) (ec53995_4549_1_2275 p ec53995_4549_1_521 ec53995_4549_1_68 (ec53995_4549_1_1999 p) (ec53995_4549_1_2639 p))

private theorem ec53995_4549_1_2896 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec53995_4549_1_1576) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1576 Bool.false (nat_lit 6399) (ec53995_4549_1_2865 p)

private theorem ec53995_4549_1_2897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1224 ec53995_4549_1_1104) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2895 p ec53995_4549_1_218

private theorem ec53995_4549_1_2899 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1580 ec53995_4549_1_1658) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1580 ec53995_4549_1_1658 Bool.false Bool.false (ec53995_4549_1_2183 p ec53995_4549_1_1569 Bool.false (nat_lit 199) (ec53995_4549_1_2189 p (ec53995_4549_1_709 p) (ec53995_4549_1_965 p) ec53995_4549_1_1046 ec53995_4549_1_925 (ec53995_4549_1_2184 p (ec53995_4549_1_667 p) ec53995_4549_1_1014 (nat_lit 2) (ec53995_4549_1_2180 p ec53995_4549_1_569 (ec53995_4549_1_667 p) (ec53995_4549_1_1982 p) (ec53995_4549_1_2590 p))) (ec53995_4549_1_2177 p ec53995_4549_1_443 (ec53995_4549_1_965 p) ec53995_4549_1_1671 (ec53995_4549_1_2609 p)) (ec53995_4549_1_836 p))) (ec53995_4549_1_2183 p ec53995_4549_1_1625 Bool.false (nat_lit 399) (ec53995_4549_1_2189 p (ec53995_4549_1_272 p) (ec53995_4549_1_667 p) ec53995_4549_1_1171 ec53995_4549_1_1011 (ec53995_4549_1_2184 p (ec53995_4549_1_169 p) ec53995_4549_1_1157 (nat_lit 50) (ec53995_4549_1_2180 p ec53995_4549_1_660 (ec53995_4549_1_169 p) (ec53995_4549_1_2146 p) (ec53995_4549_1_2176 p))) (ec53995_4549_1_2177 p ec53995_4549_1_569 (ec53995_4549_1_667 p) (ec53995_4549_1_1982 p) (ec53995_4549_1_2590 p)) (ec53995_4549_1_544 p)))

private theorem ec53995_4549_1_2905 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1422 ec53995_4549_1_1092) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2819 p (ec53995_4549_1_2177 p ec53995_4549_1_626 ec53995_4549_1_66 (ec53995_4549_1_2119 p) (ec53995_4549_1_2471 p))

private theorem ec53995_4549_1_2906 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1422 ec53995_4549_1_1092) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2905 p ec53995_4549_1_437

private theorem ec53995_4549_1_2910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3916628) ec53995_4549_1_701 (Nat.add (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) (Nat.mul (Nat.succ n) (Nat.add (Nat.add ec53995_4549_1_938 ec53995_4549_1_822) (ec53995_4549_1_715 ec53995_4549_1_583))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_668 p) (ec53995_4549_1_1419 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p) (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) (ec53995_4549_1_668 p) (ec53995_4549_1_1419 p) (ec53995_4549_1_715 ec53995_4549_1_583) (Nat.add ec53995_4549_1_938 ec53995_4549_1_822) (ec53995_4549_1_2177 p ec53995_4549_1_583 (ec53995_4549_1_668 p) (ec53995_4549_1_2060 p) (ec53995_4549_1_2547 p)) (ec53995_4549_1_2707 p)

private theorem ec53995_4549_1_2911 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3916628) ec53995_4549_1_701 (Nat.add (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) (Nat.mul (Nat.succ (nat_lit 199)) (Nat.add (Nat.add ec53995_4549_1_938 ec53995_4549_1_822) (ec53995_4549_1_715 ec53995_4549_1_583))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_668 p) (ec53995_4549_1_1419 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2910 p (nat_lit 199)

private theorem ec53995_4549_1_2912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3916628) ec53995_4549_1_701 (ec53995_4549_1_2159 p)) (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_668 p) (ec53995_4549_1_1419 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2911 p ((by decide +kernel))

private theorem ec53995_4549_1_2913 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_855 ec53995_4549_1_1058) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2250 p ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_855 ec53995_4549_1_1058 (ec53995_4549_1_2658 p) (ec53995_4549_1_2237 p ec53995_4549_1_514 ec53995_4549_1_67 (ec53995_4549_1_1956 p) (ec53995_4549_1_2623 p))

private theorem ec53995_4549_1_2914 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_855 ec53995_4549_1_1058) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2913 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_4549_1_2915 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 556799)) ec53995_4549_1_1684) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1684 Bool.false (nat_lit 556799) (ec53995_4549_1_2897 p)

private theorem ec53995_4549_1_2917 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1766 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1595 ec53995_4549_1_1766) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1595 ec53995_4549_1_1766 Bool.false Bool.false (ec53995_4549_1_2896 p)

private theorem ec53995_4549_1_2918 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1177 ec53995_4549_1_1101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2279 p ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_1177 ec53995_4549_1_1101 (ec53995_4549_1_2294 p ec53995_4549_1_67 ec53995_4549_1_1138 (nat_lit 6) (ec53995_4549_1_2273 p ec53995_4549_1_571 ec53995_4549_1_67 (ec53995_4549_1_2043 p) (ec53995_4549_1_2629 p))) (ec53995_4549_1_2273 p ec53995_4549_1_521 ec53995_4549_1_68 (ec53995_4549_1_1999 p) (ec53995_4549_1_2639 p))

private theorem ec53995_4549_1_2919 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1301 ec53995_4549_1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2282 p (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) ec53995_4549_1_1301 ec53995_4549_1_869 (ec53995_4549_1_2273 p ec53995_4549_1_685 (ec53995_4549_1_665 p) (ec53995_4549_1_2157 p) (ec53995_4549_1_2593 p)) (ec53995_4549_1_2715 p)

private theorem ec53995_4549_1_2926 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec53995_4549_1_1754) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2183 p ec53995_4549_1_1754 Bool.false (nat_lit 19199) (ec53995_4549_1_2906 p)

private theorem ec53995_4549_1_2929 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_906 ec53995_4549_1_1131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2247 p ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_906 ec53995_4549_1_1131 (ec53995_4549_1_2248 p ec53995_4549_1_620 ec53995_4549_1_855 (nat_lit 594) (ec53995_4549_1_2658 p)) (ec53995_4549_1_2246 p ec53995_4549_1_64 ec53995_4549_1_1087 (nat_lit 256) (ec53995_4549_1_2237 p ec53995_4549_1_561 ec53995_4549_1_64 (ec53995_4549_1_2002 p) (ec53995_4549_1_2616 p)))

private theorem ec53995_4549_1_2930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_906 ec53995_4549_1_1131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2929 p ec53995_4549_1_442

private theorem ec53995_4549_1_2935 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 26841599)) ec53995_4549_1_1542) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1542 Bool.false (nat_lit 26841599) (ec53995_4549_1_2914 p)

private theorem ec53995_4549_1_2944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) ec53995_4549_1_66 ec53995_4549_1_1056 → @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1670 ec53995_4549_1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2287 p ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_1670 ec53995_4549_1_1056 (ec53995_4549_1_2918 p)

private theorem ec53995_4549_1_2947 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 104849)) ec53995_4549_1_1573) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1573 Bool.false (nat_lit 104849) (ec53995_4549_1_2930 p)

private theorem ec53995_4549_1_2958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1301 ec53995_4549_1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2919 p (ec53995_4549_1_2476 p)

private theorem ec53995_4549_1_2963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1597 ec53995_4549_1_1623) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2317 p ec53995_4549_1_1623 Bool.false Bool.false (ec53995_4549_1_2947 p)

private theorem ec53995_4549_1_2964 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1597 ec53995_4549_1_1742) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2317 p ec53995_4549_1_1742 Bool.false Bool.true (ec53995_4549_1_2947 p)

private theorem ec53995_4549_1_2968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1615) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1615 Bool.false (nat_lit 799) (ec53995_4549_1_2958 p)

private theorem ec53995_4549_1_2978 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1548 ec53995_4549_1_1622) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2679 p (ec53995_4549_1_2183 p ec53995_4549_1_1601 Bool.false (nat_lit 19199) (ec53995_4549_1_2188 p (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_969 ec53995_4549_1_1153 (ec53995_4549_1_2180 p ec53995_4549_1_504 (ec53995_4549_1_208 p) (ec53995_4549_1_1919 p) (ec53995_4549_1_2597 p)) (ec53995_4549_1_2470 p) (ec53995_4549_1_2423 p)))

private theorem ec53995_4549_1_2983 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_828 ec53995_4549_1_942) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2245 p (ec53995_4549_1_157 p) (ec53995_4549_1_676 p) ec53995_4549_1_828 ec53995_4549_1_942 (ec53995_4549_1_2239 p ec53995_4549_1_22 (ec53995_4549_1_157 p) ec53995_4549_1_389 (ec53995_4549_1_2660 p)) (ec53995_4549_1_2239 p ec53995_4549_1_260 (ec53995_4549_1_676 p) (ec53995_4549_1_1637 p) (ec53995_4549_1_2642 p))

private theorem ec53995_4549_1_2985 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_697 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_799) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_799 (ec53995_4549_1_697 p η) (ec53995_4549_1_2533 p η C f) (ec53995_4549_1_2860 p η C f)

private theorem ec53995_4549_1_2986 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_697 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_799) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_799 (ec53995_4549_1_697 p η) (ec53995_4549_1_2533 p η C f) (ec53995_4549_1_2860 p η C f)

private theorem ec53995_4549_1_2987 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_697 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_779) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_779 (ec53995_4549_1_697 p η) (ec53995_4549_1_2532 p η C f) (ec53995_4549_1_2859 p η C f)

private theorem ec53995_4549_1_2988 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_779 (ec53995_4549_1_2532 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_779 (ec53995_4549_1_697 p η) (ec53995_4549_1_2532 p η C f) (ec53995_4549_1_2859 p η C f)

private theorem ec53995_4549_1_2989 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_799 (ec53995_4549_1_2533 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_799 (ec53995_4549_1_697 p η) (ec53995_4549_1_2533 p η C f) (ec53995_4549_1_2860 p η C f)

private theorem ec53995_4549_1_2990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_697 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_779) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_779 (ec53995_4549_1_697 p η) (ec53995_4549_1_2532 p η C f) (ec53995_4549_1_2859 p η C f)

private theorem ec53995_4549_1_3007 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_1788 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1636 ec53995_4549_1_1788) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1636 ec53995_4549_1_1788 Bool.false Bool.false (ec53995_4549_1_2968 p)

private theorem ec53995_4549_1_3010 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_909 ec53995_4549_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2721 p (ec53995_4549_1_2275 p ec53995_4549_1_571 ec53995_4549_1_67 (ec53995_4549_1_2043 p) (ec53995_4549_1_2629 p))

private theorem ec53995_4549_1_3011 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_909 ec53995_4549_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3010 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_4549_1_3012 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2241 p) (ec53995_4549_1_877 p) ec53995_4549_1_908 → @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1491 ec53995_4549_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2250 p (ec53995_4549_1_803 p) (ec53995_4549_1_877 p) ec53995_4549_1_1491 ec53995_4549_1_908 (ec53995_4549_1_2983 p)

private theorem ec53995_4549_1_3015 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1699 ec53995_4549_1_1749) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2710 p (ec53995_4549_1_2645 p)

private theorem ec53995_4549_1_3017 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_929 ec53995_4549_1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2752 p (ec53995_4549_1_2291 p ec53995_4549_1_64 ec53995_4549_1_1184 (nat_lit 256) (ec53995_4549_1_2275 p ec53995_4549_1_606 ec53995_4549_1_64 (ec53995_4549_1_2075 p) (ec53995_4549_1_2620 p)))

private theorem ec53995_4549_1_3018 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_929 ec53995_4549_1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3017 p ec53995_4549_1_442

private theorem ec53995_4549_1_3023 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 3340799)) ec53995_4549_1_1572) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1572 Bool.false (nat_lit 3340799) (ec53995_4549_1_3011 p)

private theorem ec53995_4549_1_3024 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)) (Nat.add ec53995_4549_1_1506 ec53995_4549_1_1522) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2800 p η C f (ec53995_4549_1_2560 p η C f ec53995_4549_1_881 (ec53995_4549_1_638 p) (ec53995_4549_1_2551 p η C f) (ec53995_4549_1_2556 p η C f))

private theorem ec53995_4549_1_3025 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_638 p)) (Nat.add ec53995_4549_1_1510 ec53995_4549_1_1517) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2801 p η C f (ec53995_4549_1_2557 p η C f ec53995_4549_1_887 (ec53995_4549_1_638 p) (ec53995_4549_1_2552 p η C f) (ec53995_4549_1_2561 p η C f))

private theorem ec53995_4549_1_3027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_199 p)) (Nat.mul (nat_lit 8) ec53995_4549_1_1023) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (Nat.add (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec53995_4549_1_1023) ec53995_4549_1_1494)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) ec53995_4549_1_1494 (Nat.mul (nat_lit 8) ec53995_4549_1_1023) (ec53995_4549_1_2861 p η C f)

private theorem ec53995_4549_1_3032 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_199 p)) (Nat.mul (nat_lit 8) ec53995_4549_1_1007) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (Nat.add (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec53995_4549_1_1007) ec53995_4549_1_1485)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) ec53995_4549_1_1485 (Nat.mul (nat_lit 8) ec53995_4549_1_1007) (ec53995_4549_1_2858 p η C f)

private theorem ec53995_4549_1_3033 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 13049)) ec53995_4549_1_1613) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1613 Bool.false (nat_lit 13049) (ec53995_4549_1_3018 p)

private theorem ec53995_4549_1_3034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1813 ec53995_4549_1_1735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1813 ec53995_4549_1_1735 Bool.false Bool.false (ec53995_4549_1_2284 p ec53995_4549_1_1801 Bool.false (nat_lit 799) (ec53995_4549_1_2287 p (ec53995_4549_1_286 p) (ec53995_4549_1_671 p) ec53995_4549_1_1400 ec53995_4549_1_1329 (ec53995_4549_1_2333 p (nat_lit 500) (ec53995_4549_1_2537 p)) (ec53995_4549_1_2275 p ec53995_4549_1_728 (ec53995_4549_1_671 p) (ec53995_4549_1_2198 p) (ec53995_4549_1_2536 p)) (ec53995_4549_1_543 p))) (ec53995_4549_1_2772 p)

private theorem ec53995_4549_1_3038 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2038 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2053 ec53995_4549_1_2038) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2053 ec53995_4549_1_2038 Bool.false Bool.false (ec53995_4549_1_3015 p)

private theorem ec53995_4549_1_3056 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_1695 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1642 ec53995_4549_1_1695) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1642 ec53995_4549_1_1695 Bool.false Bool.false (ec53995_4549_1_3033 p)

private theorem ec53995_4549_1_3058 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_838 p)) ec53995_4549_1_1486 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p))) (Nat.add ec53995_4549_1_1476 ec53995_4549_1_1486) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p) ec53995_4549_1_1476 ec53995_4549_1_1486 (ec53995_4549_1_2987 p η C f)

private theorem ec53995_4549_1_3059 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_838 p)) ec53995_4549_1_1488 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p))) (Nat.add ec53995_4549_1_1475 ec53995_4549_1_1488) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p) ec53995_4549_1_1475 ec53995_4549_1_1488 (ec53995_4549_1_2986 p η C f)

private theorem ec53995_4549_1_3062 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2024 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2083 ec53995_4549_1_2024) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_2083 ec53995_4549_1_2024 Bool.false Bool.false (ec53995_4549_1_3034 p)

private theorem ec53995_4549_1_3064 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_834 ec53995_4549_1_890) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2689 p (ec53995_4549_1_2274 p (nat_lit 100) (ec53995_4549_1_2659 p))

private theorem ec53995_4549_1_3065 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_834 ec53995_4549_1_890) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3064 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_4549_1_3068 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_877 p) (ec53995_4549_1_245 p ec53995_4549_1_641) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_885 ec53995_4549_1_1626) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2247 p (ec53995_4549_1_877 p) (ec53995_4549_1_245 p ec53995_4549_1_641) ec53995_4549_1_885 ec53995_4549_1_1626 (ec53995_4549_1_2239 p ec53995_4549_1_153 (ec53995_4549_1_877 p) (ec53995_4549_1_1189 p) (ec53995_4549_1_2648 p)) (ec53995_4549_1_2716 p)

private theorem ec53995_4549_1_3072 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1673 ec53995_4549_1_1998) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1673 ec53995_4549_1_1998 Bool.false Bool.false (ec53995_4549_1_2183 p ec53995_4549_1_1654 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2178 p) (ec53995_4549_1_668 p) (ec53995_4549_1_298 p) ec53995_4549_1_1047 ec53995_4549_1_1185 (ec53995_4549_1_2180 p ec53995_4549_1_583 (ec53995_4549_1_668 p) (ec53995_4549_1_2060 p) (ec53995_4549_1_2547 p)) (ec53995_4549_1_2185 p (ec53995_4549_1_169 p) ec53995_4549_1_1153 (nat_lit 4) (ec53995_4549_1_2470 p)) (ec53995_4549_1_546 p))) (ec53995_4549_1_2899 p)

private theorem ec53995_4549_1_3073 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1745 ec53995_4549_1_1790) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2782 p (ec53995_4549_1_2284 p ec53995_4549_1_1776 Bool.false (nat_lit 556799) (ec53995_4549_1_2282 p (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_1250 ec53995_4549_1_1349 (ec53995_4549_1_2273 p ec53995_4549_1_657 (ec53995_4549_1_208 p) (ec53995_4549_1_2143 p) (ec53995_4549_1_2603 p)) (ec53995_4549_1_2538 p) (ec53995_4549_1_2423 p)))

private theorem ec53995_4549_1_3074 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 891032)) ec53995_4549_1_1481) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1481 Bool.true (nat_lit 891032) (ec53995_4549_1_3065 p)

private theorem ec53995_4549_1_3083 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_668 p) ec53995_4549_1_641) (Nat.add ec53995_4549_1_1006 ec53995_4549_1_926) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2276 p) (ec53995_4549_1_668 p) ec53995_4549_1_641 ec53995_4549_1_1006 ec53995_4549_1_926 (ec53995_4549_1_2275 p ec53995_4549_1_359 (ec53995_4549_1_668 p) (ec53995_4549_1_1831 p) (ec53995_4549_1_2652 p)) (ec53995_4549_1_2718 p)

private theorem ec53995_4549_1_3100 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1602 ec53995_4549_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2872 p (ec53995_4549_1_2237 p ec53995_4549_1_391 ec53995_4549_1_66 (ec53995_4549_1_1827 p) (ec53995_4549_1_2638 p))

private theorem ec53995_4549_1_3101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1602 ec53995_4549_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3100 p ec53995_4549_1_437

private theorem ec53995_4549_1_3102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_756 (ec53995_4549_1_2531 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_756 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2531 p η C f) (ec53995_4549_1_2988 p η C f)

private theorem ec53995_4549_1_3103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_607 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_756) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_756 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2531 p η C f) (ec53995_4549_1_2988 p η C f)

private theorem ec53995_4549_1_3104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_607 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_751) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_751 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2530 p η C f) (ec53995_4549_1_2989 p η C f)

private theorem ec53995_4549_1_3105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_607 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_756) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_756 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2531 p η C f) (ec53995_4549_1_2988 p η C f)

private theorem ec53995_4549_1_3106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_607 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_751) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_751 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2530 p η C f) (ec53995_4549_1_2989 p η C f)

private theorem ec53995_4549_1_3107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_751 (ec53995_4549_1_2530 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_751 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2530 p η C f) (ec53995_4549_1_2989 p η C f)

private theorem ec53995_4549_1_3111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_852 ec53995_4549_1_991) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2751 p (ec53995_4549_1_2273 p ec53995_4549_1_302 (ec53995_4549_1_676 p) (ec53995_4549_1_1639 p) (ec53995_4549_1_2661 p))

private theorem ec53995_4549_1_3118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2055 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2079 ec53995_4549_1_2055) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_2079 ec53995_4549_1_2055 Bool.false Bool.false (ec53995_4549_1_3073 p)

private theorem ec53995_4549_1_3122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 4473599)) ec53995_4549_1_1838) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1838 Bool.false (nat_lit 4473599) (ec53995_4549_1_3101 p)

private theorem ec53995_4549_1_3124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_697 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add (nat_lit 0) ec53995_4549_1_1483) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2559 p η C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_697 p η) (nat_lit 0) ec53995_4549_1_1483 (ec53995_4549_1_2565 p η C f) (ec53995_4549_1_2985 p η C f)

private theorem ec53995_4549_1_3126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2276 p) (ec53995_4549_1_877 p) ec53995_4549_1_943 → @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1523 ec53995_4549_1_943) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2287 p (ec53995_4549_1_803 p) (ec53995_4549_1_877 p) ec53995_4549_1_1523 ec53995_4549_1_943 (ec53995_4549_1_3111 p)

private theorem ec53995_4549_1_3130 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1638 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1850 ec53995_4549_1_1638) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1850 ec53995_4549_1_1638 Bool.false Bool.false (ec53995_4549_1_3122 p)

private theorem ec53995_4549_1_3137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1749 ec53995_4549_1_1595) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1749 ec53995_4549_1_1595 Bool.false Bool.false (ec53995_4549_1_2645 p) (ec53995_4549_1_2896 p)

private theorem ec53995_4549_1_3142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_804 ec53995_4549_1_1429) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_804 ec53995_4549_1_1429 Bool.true Bool.true (ec53995_4549_1_2183 p ec53995_4549_1_752 Bool.true (nat_lit 265856) (ec53995_4549_1_2187 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_723 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2178 p)) (ec53995_4549_1_2177 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3916628)) (ec53995_4549_1_2636 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_4549_1_2882 p)

private theorem ec53995_4549_1_3158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_877 p)) (ec53995_4549_1_802 ec53995_4549_1_160) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112873076) ec53995_4549_1_791 (Nat.add (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) (Nat.mul (Nat.succ n) (Nat.add (ec53995_4549_1_802 ec53995_4549_1_160) (Nat.add ec53995_4549_1_1006 ec53995_4549_1_926))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1124 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) (ec53995_4549_1_1124 p) (ec53995_4549_1_877 p) (Nat.add ec53995_4549_1_1006 ec53995_4549_1_926) (ec53995_4549_1_802 ec53995_4549_1_160) (ec53995_4549_1_3083 p)

private theorem ec53995_4549_1_3159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53995_4549_1_607 p η C f))) (Nat.mul (nat_lit 8) ec53995_4549_1_1454) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2573 p η C f (ec53995_4549_1_607 p η C f) ec53995_4549_1_1454 (nat_lit 8) (ec53995_4549_1_3104 p η C f)

private theorem ec53995_4549_1_3160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1581 ec53995_4549_1_1772) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1581 ec53995_4549_1_1772 Bool.false Bool.false (ec53995_4549_1_2183 p ec53995_4549_1_1562 Bool.false (nat_lit 19199) (ec53995_4549_1_2189 p ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_1085 ec53995_4549_1_910 (ec53995_4549_1_2180 p ec53995_4549_1_626 ec53995_4549_1_66 (ec53995_4549_1_2119 p) (ec53995_4549_1_2471 p)) (ec53995_4549_1_2177 p ec53995_4549_1_412 ec53995_4549_1_338 ec53995_4549_1_1511 (ec53995_4549_1_2613 p)) ec53995_4549_1_590)) (ec53995_4549_1_2926 p)

private theorem ec53995_4549_1_3161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_697 p η) ec53995_4549_1_1472 → @LE.le Real Real.instLE (ec53995_4549_1_607 p η C f) (ec53995_4549_1_697 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1455 ec53995_4549_1_1472) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_607 p η C f) (ec53995_4549_1_697 p η) ec53995_4549_1_1455 ec53995_4549_1_1472 (ec53995_4549_1_3105 p η C f)

private theorem ec53995_4549_1_3162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2105 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2035 ec53995_4549_1_2105) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2035 ec53995_4549_1_2105 Bool.false Bool.false (ec53995_4549_1_3137 p)

private theorem ec53995_4549_1_3178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1670 ec53995_4549_1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2944 p (ec53995_4549_1_2275 p ec53995_4549_1_483 ec53995_4549_1_66 (ec53995_4549_1_1957 p) (ec53995_4549_1_2646 p))

private theorem ec53995_4549_1_3179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1670 ec53995_4549_1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3178 p ec53995_4549_1_437

private theorem ec53995_4549_1_3183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_865 ec53995_4549_1_941) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2813 p (ec53995_4549_1_2720 p)

private theorem ec53995_4549_1_3184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_865 ec53995_4549_1_941) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3183 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_4549_1_3185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1638 ec53995_4549_1_1699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2864 p (ec53995_4549_1_2675 p)

private theorem ec53995_4549_1_3192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_673 p) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1532 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2680 p η C f (ec53995_4549_1_2858 p η C f)

private theorem ec53995_4549_1_3194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1782 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_724) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_724 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2520 p η C f) (ec53995_4549_1_3107 p η C f)

private theorem ec53995_4549_1_3196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1782 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_719) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_719 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2521 p η C f) (ec53995_4549_1_3102 p η C f)

private theorem ec53995_4549_1_3197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_719 (ec53995_4549_1_2521 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_719 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2521 p η C f) (ec53995_4549_1_3102 p η C f)

private theorem ec53995_4549_1_3198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_724 (ec53995_4549_1_2520 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_724 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2520 p η C f) (ec53995_4549_1_3107 p η C f)

private theorem ec53995_4549_1_3199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1782 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_724) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_724 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2520 p η C f) (ec53995_4549_1_3107 p η C f)

private theorem ec53995_4549_1_3206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 556799)) ec53995_4549_1_1893) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1893 Bool.false (nat_lit 556799) (ec53995_4549_1_3179 p)

private theorem ec53995_4549_1_3208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 110900)) ec53995_4549_1_1503) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1503 Bool.true (nat_lit 110900) (ec53995_4549_1_3184 p)

private theorem ec53995_4549_1_3224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1485 → @LT.lt Real Real.instLT (ec53995_4549_1_636 p η C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1477 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2566 p η C f (ec53995_4549_1_636 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1477 ec53995_4549_1_1485 (ec53995_4549_1_3159 p η C f)

private theorem ec53995_4549_1_3225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_1789 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1524 ec53995_4549_1_1789) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1524 ec53995_4549_1_1789 Bool.true Bool.false (ec53995_4549_1_3208 p)

private theorem ec53995_4549_1_3226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_1701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1899 ec53995_4549_1_1701) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_1899 ec53995_4549_1_1701 Bool.false Bool.false (ec53995_4549_1_3206 p)

private theorem ec53995_4549_1_3241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1491 ec53995_4549_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3012 p (ec53995_4549_1_2237 p ec53995_4549_1_153 (ec53995_4549_1_877 p) (ec53995_4549_1_1189 p) (ec53995_4549_1_2648 p))

private theorem ec53995_4549_1_3252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_607 p η C f) ec53995_4549_1_1458 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)) (Nat.add ec53995_4549_1_1439 ec53995_4549_1_1458) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2576 p η C f (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f) ec53995_4549_1_1439 ec53995_4549_1_1458 (ec53995_4549_1_3199 p η C f)

private theorem ec53995_4549_1_3253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_607 p η C f) ec53995_4549_1_1461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)) (Nat.add ec53995_4549_1_1444 ec53995_4549_1_1461) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2572 p η C f (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f) ec53995_4549_1_1444 ec53995_4549_1_1461 (ec53995_4549_1_3196 p η C f)

private theorem ec53995_4549_1_3254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1689 ec53995_4549_1_1560) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2724 p (ec53995_4549_1_2935 p)

private theorem ec53995_4549_1_3257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1854 p C f) ec53995_4549_1_1620 → @Eq Real (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1443 ec53995_4549_1_1620) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) ec53995_4549_1_1443 ec53995_4549_1_1620 (ec53995_4549_1_3194 p η C f)

private theorem ec53995_4549_1_3276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_937 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_693) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_693 (ec53995_4549_1_937 p) (ec53995_4549_1_2512 p η C f) (ec53995_4549_1_3197 p η C f)

private theorem ec53995_4549_1_3278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_698 (ec53995_4549_1_2513 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_698 (ec53995_4549_1_937 p) (ec53995_4549_1_2513 p η C f) (ec53995_4549_1_3198 p η C f)

private theorem ec53995_4549_1_3279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_693 (ec53995_4549_1_2512 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_693 (ec53995_4549_1_937 p) (ec53995_4549_1_2512 p η C f) (ec53995_4549_1_3197 p η C f)

private theorem ec53995_4549_1_3280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_937 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_698) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_698 (ec53995_4549_1_937 p) (ec53995_4549_1_2513 p η C f) (ec53995_4549_1_3198 p η C f)

private theorem ec53995_4549_1_3282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1491 ec53995_4549_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3241 p (ec53995_4549_1_2581 p)

private theorem ec53995_4549_1_3285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec53995_4549_1_1740) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2251 p ec53995_4549_1_1740 Bool.false (nat_lit 6399) (ec53995_4549_1_3282 p)

private theorem ec53995_4549_1_3313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1597 ec53995_4549_1_1623) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2963 p (ec53995_4549_1_2802 p)

private theorem ec53995_4549_1_3316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_1852 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1766 ec53995_4549_1_1852) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1766 ec53995_4549_1_1852 Bool.false Bool.false (ec53995_4549_1_3285 p)

private theorem ec53995_4549_1_3319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53995_4549_1_937 p)) (Nat.mul (nat_lit 10000) ec53995_4549_1_1423) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2568 p η C f (ec53995_4549_1_937 p) ec53995_4549_1_1423 (nat_lit 10000) (ec53995_4549_1_3280 p η C f)

private theorem ec53995_4549_1_3320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53995_4549_1_937 p)) (Nat.mul (nat_lit 10000) ec53995_4549_1_1420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2582 p η C f (nat_lit 10000) (ec53995_4549_1_3276 p η C f)

private theorem ec53995_4549_1_3322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec53995_4549_1_937 p)) (Nat.mul (nat_lit 16384) ec53995_4549_1_1420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2582 p η C f (nat_lit 16384) (ec53995_4549_1_3276 p η C f)

private theorem ec53995_4549_1_3324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2076 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1997 ec53995_4549_1_2076) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_1997 ec53995_4549_1_2076 Bool.false Bool.false (ec53995_4549_1_3313 p)

private theorem ec53995_4549_1_3331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1466 ec53995_4549_1_1976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2829 p (ec53995_4549_1_2978 p)

private theorem ec53995_4549_1_3358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_2132 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_651) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_651 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2417 p η C f) (ec53995_4549_1_3278 p η C f)

private theorem ec53995_4549_1_3359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_651 (ec53995_4549_1_2417 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_651 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2417 p η C f) (ec53995_4549_1_3278 p η C f)

private theorem ec53995_4549_1_3360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_2132 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_645) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_645 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2416 p η C f) (ec53995_4549_1_3279 p η C f)

private theorem ec53995_4549_1_3361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_2132 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_651) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_651 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2417 p η C f) (ec53995_4549_1_3278 p η C f)

private theorem ec53995_4549_1_3362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_2132 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_645) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_645 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2416 p η C f) (ec53995_4549_1_3279 p η C f)

private theorem ec53995_4549_1_3363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_645 (ec53995_4549_1_2416 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_645 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2416 p η C f) (ec53995_4549_1_3279 p η C f)

private theorem ec53995_4549_1_3380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1523 ec53995_4549_1_943) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3126 p (ec53995_4549_1_2275 p ec53995_4549_1_160 (ec53995_4549_1_877 p) (ec53995_4549_1_1196 p) (ec53995_4549_1_2667 p))

private theorem ec53995_4549_1_3383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1717 ec53995_4549_1_1599) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2840 p (ec53995_4549_1_3023 p)

private theorem ec53995_4549_1_3390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_875 ec53995_4549_1_1498) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2747 p (ec53995_4549_1_3074 p)

private theorem ec53995_4549_1_3418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1524 ec53995_4549_1_1789) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3225 p (ec53995_4549_1_2284 p ec53995_4549_1_1778 Bool.false (nat_lit 799) (ec53995_4549_1_2287 p (ec53995_4549_1_671 p) (ec53995_4549_1_665 p) ec53995_4549_1_1338 ec53995_4549_1_1294 (ec53995_4549_1_2273 p ec53995_4549_1_728 (ec53995_4549_1_671 p) (ec53995_4549_1_2198 p) (ec53995_4549_1_2536 p)) (ec53995_4549_1_2275 p ec53995_4549_1_685 (ec53995_4549_1_665 p) (ec53995_4549_1_2157 p) (ec53995_4549_1_2593 p)) (ec53995_4549_1_1238 p)))

private theorem ec53995_4549_1_3423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112873076) ec53995_4549_1_791 (Nat.add (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) (Nat.mul (Nat.succ n) (Nat.add (ec53995_4549_1_802 ec53995_4549_1_160) (Nat.add ec53995_4549_1_1006 ec53995_4549_1_926))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1124 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3158 p (ec53995_4549_1_2273 p ec53995_4549_1_160 (ec53995_4549_1_877 p) (ec53995_4549_1_1196 p) (ec53995_4549_1_2667 p))

private theorem ec53995_4549_1_3424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112873076) ec53995_4549_1_791 (Nat.add (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) (Nat.mul (Nat.succ (nat_lit 799)) (Nat.add (ec53995_4549_1_802 ec53995_4549_1_160) (Nat.add ec53995_4549_1_1006 ec53995_4549_1_926))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1124 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3423 p (nat_lit 799)

private theorem ec53995_4549_1_3425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112873076) ec53995_4549_1_791 (ec53995_4549_1_2265 p)) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1124 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3424 p ((by decide +kernel))

private theorem ec53995_4549_1_3440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p))) (Nat.add ec53995_4549_1_1475 ec53995_4549_1_1488) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3059 p η C f (ec53995_4549_1_2857 p η C f)

private theorem ec53995_4549_1_3441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_697 p η) (ec53995_4549_1_838 p))) (Nat.add ec53995_4549_1_1476 ec53995_4549_1_1486) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3058 p η C f (ec53995_4549_1_2862 p η C f)

private theorem ec53995_4549_1_3464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_2121 p η C f) ec53995_4549_1_1911 → @Eq Real (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2121 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1383 ec53995_4549_1_1911) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2121 p η C f) ec53995_4549_1_1383 ec53995_4549_1_1911 (ec53995_4549_1_3358 p η C f)

private theorem ec53995_4549_1_3465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_2121 p η C f) ec53995_4549_1_1909 → @Eq Real (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2121 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1399 ec53995_4549_1_1909) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2121 p η C f) ec53995_4549_1_1399 ec53995_4549_1_1909 (ec53995_4549_1_3362 p η C f)

private theorem ec53995_4549_1_3468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1642 ec53995_4549_1_1695) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3056 p (ec53995_4549_1_2894 p)

private theorem ec53995_4549_1_3469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1523 ec53995_4549_1_943) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3380 p (ec53995_4549_1_2581 p)

private theorem ec53995_4549_1_3470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_615 (ec53995_4549_1_2399 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_615 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2399 p η C f) (ec53995_4549_1_3359 p η C f)

private theorem ec53995_4549_1_3471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1433 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_623) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_623 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2400 p η C f) (ec53995_4549_1_3363 p η C f)

private theorem ec53995_4549_1_3472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1433 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_615 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2399 p η C f) (ec53995_4549_1_3359 p η C f)

private theorem ec53995_4549_1_3473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1433 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_623) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_623 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2400 p η C f) (ec53995_4549_1_3363 p η C f)

private theorem ec53995_4549_1_3474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1433 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_615) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_615 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2399 p η C f) (ec53995_4549_1_3359 p η C f)

private theorem ec53995_4549_1_3475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_623 (ec53995_4549_1_2400 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_623 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2400 p η C f) (ec53995_4549_1_3363 p η C f)

private theorem ec53995_4549_1_3489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.mul (Nat.succ (nat_lit 799)) ec53995_4549_1_1775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2284 p ec53995_4549_1_1775 Bool.false (nat_lit 799) (ec53995_4549_1_3469 p)

private theorem ec53995_4549_1_3502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1623 ec53995_4549_1_1850) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2831 p (ec53995_4549_1_3122 p)

private theorem ec53995_4549_1_3504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2023 ec53995_4549_1_2108) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_2023 ec53995_4549_1_2108 Bool.false Bool.false (ec53995_4549_1_3468 p)

private theorem ec53995_4549_1_3507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1850 ec53995_4549_1_1638) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3130 p (ec53995_4549_1_2827 p)

private theorem ec53995_4549_1_3509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1499 ec53995_4549_1_1668) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2828 p (ec53995_4549_1_3142 p)

private theorem ec53995_4549_1_3510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2074 ec53995_4549_1_2031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2074 ec53995_4549_1_2031 Bool.false Bool.false (ec53995_4549_1_3502 p)

private theorem ec53995_4549_1_3516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1433 p η) ec53995_4549_1_1364 → @Eq Real (ec53995_4549_1_1433 p η) (ec53995_4549_1_1344 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1888 ec53995_4549_1_1364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1344 p η) (ec53995_4549_1_1433 p η) ec53995_4549_1_1888 ec53995_4549_1_1364 (ec53995_4549_1_3441 p η C f)

private theorem ec53995_4549_1_3517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1433 p η) ec53995_4549_1_1348 → @Eq Real (ec53995_4549_1_1433 p η) (ec53995_4549_1_1344 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1890 ec53995_4549_1_1348) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1344 p η) (ec53995_4549_1_1433 p η) ec53995_4549_1_1890 ec53995_4549_1_1348 (ec53995_4549_1_3440 p η C f)

private theorem ec53995_4549_1_3520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1453 ec53995_4549_1_2039) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2812 p (ec53995_4549_1_3160 p)

private theorem ec53995_4549_1_3530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_2142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1966 ec53995_4549_1_2142) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_1966 ec53995_4549_1_2142 Bool.true Bool.false (ec53995_4549_1_3509 p)

private theorem ec53995_4549_1_3531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_2132 p η C f) ec53995_4549_1_1397 → @LT.lt Real Real.instLT (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1361 ec53995_4549_1_1397) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2579 p η C f (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) ec53995_4549_1_1361 ec53995_4549_1_1397 (ec53995_4549_1_3473 p η C f)

private theorem ec53995_4549_1_3532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_2132 p η C f) ec53995_4549_1_1375 → @LT.lt Real Real.instLT (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1362 ec53995_4549_1_1375) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2566 p η C f (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) ec53995_4549_1_1362 ec53995_4549_1_1375 (ec53995_4549_1_3474 p η C f)

private theorem ec53995_4549_1_3542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_2101 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_2131 ec53995_4549_1_2101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_2131 ec53995_4549_1_2101 Bool.false Bool.false (ec53995_4549_1_3520 p)

private theorem ec53995_4549_1_3543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1891 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_588) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_588 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2366 p η C f) (ec53995_4549_1_3475 p η C f)

private theorem ec53995_4549_1_3544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1891 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_588) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_588 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2366 p η C f) (ec53995_4549_1_3475 p η C f)

private theorem ec53995_4549_1_3545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_588 (ec53995_4549_1_2366 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_588 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2366 p η C f) (ec53995_4549_1_3475 p η C f)

private theorem ec53995_4549_1_3546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1891 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_596) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_596 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2365 p η C f) (ec53995_4549_1_3470 p η C f)

private theorem ec53995_4549_1_3547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1891 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_596) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_596 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2365 p η C f) (ec53995_4549_1_3470 p η C f)

private theorem ec53995_4549_1_3548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_596 (ec53995_4549_1_2365 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_596 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2365 p η C f) (ec53995_4549_1_3470 p η C f)

private theorem ec53995_4549_1_3572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_638 p) (ec53995_4549_1_989 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1521 ec53995_4549_1_1451) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2579 p η C f (ec53995_4549_1_638 p) (ec53995_4549_1_989 p) ec53995_4549_1_1521 ec53995_4549_1_1451 (ec53995_4549_1_2558 p η C f ec53995_4549_1_881 (ec53995_4549_1_638 p) (ec53995_4549_1_2551 p η C f) (ec53995_4549_1_2556 p η C f)) (ec53995_4549_1_3322 p η C f)

private theorem ec53995_4549_1_3589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_636 p η C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1477 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3224 p η C f (ec53995_4549_1_2858 p η C f)

private theorem ec53995_4549_1_3591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1864 p η C f) ec53995_4549_1_1858 → @Eq Real (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_1864 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1334 ec53995_4549_1_1858) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_1864 p η C f) ec53995_4549_1_1334 ec53995_4549_1_1858 (ec53995_4549_1_3543 p η C f)

private theorem ec53995_4549_1_3592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1864 p η C f) ec53995_4549_1_1857 → @Eq Real (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_1864 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1340 ec53995_4549_1_1857) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_1864 p η C f) ec53995_4549_1_1340 ec53995_4549_1_1857 (ec53995_4549_1_3547 p η C f)

private theorem ec53995_4549_1_3595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_383 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_552) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_552 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2355 p η C f) (ec53995_4549_1_3545 p η C f)

private theorem ec53995_4549_1_3596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_562 (ec53995_4549_1_2356 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_562 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2356 p η C f) (ec53995_4549_1_3548 p η C f)

private theorem ec53995_4549_1_3597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_383 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_562) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_562 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2356 p η C f) (ec53995_4549_1_3548 p η C f)

private theorem ec53995_4549_1_3598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_552 (ec53995_4549_1_2355 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_552 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2355 p η C f) (ec53995_4549_1_3545 p η C f)

private theorem ec53995_4549_1_3599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_383 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_552) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_552 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2355 p η C f) (ec53995_4549_1_3545 p η C f)

private theorem ec53995_4549_1_3600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_383 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_562) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_562 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2356 p η C f) (ec53995_4549_1_3548 p η C f)

private theorem ec53995_4549_1_3614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2073 ec53995_4549_1_2000) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2833 p (ec53995_4549_1_3254 p)

private theorem ec53995_4549_1_3615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1899 ec53995_4549_1_1701) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3226 p (ec53995_4549_1_2915 p)

private theorem ec53995_4549_1_3616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (ec53995_4549_1_607 p η C f) (ec53995_4549_1_697 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1455 ec53995_4549_1_1472) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3161 p η C f (ec53995_4549_1_2990 p η C f)

private theorem ec53995_4549_1_3639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53995_4549_1_383 p C f))) (Nat.mul (nat_lit 8) ec53995_4549_1_1284) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2573 p η C f (ec53995_4549_1_383 p C f) ec53995_4549_1_1284 (nat_lit 8) (ec53995_4549_1_3600 p η C f)

private theorem ec53995_4549_1_3640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53995_4549_1_383 p C f))) (Nat.mul (nat_lit 8) ec53995_4549_1_1295) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2578 p η C f (ec53995_4549_1_383 p C f) ec53995_4549_1_1295 (nat_lit 8) (ec53995_4549_1_3599 p η C f)

private theorem ec53995_4549_1_3643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1891 p η C f) ec53995_4549_1_1339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_383 p C f) (ec53995_4549_1_1891 p η C f)) (Nat.add ec53995_4549_1_1285 ec53995_4549_1_1339) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2576 p η C f (ec53995_4549_1_383 p C f) (ec53995_4549_1_1891 p η C f) ec53995_4549_1_1285 ec53995_4549_1_1339 (ec53995_4549_1_3597 p η C f)

private theorem ec53995_4549_1_3644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1891 p η C f) ec53995_4549_1_1343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_383 p C f) (ec53995_4549_1_1891 p η C f)) (Nat.add ec53995_4549_1_1297 ec53995_4549_1_1343) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2572 p η C f (ec53995_4549_1_383 p C f) (ec53995_4549_1_1891 p η C f) ec53995_4549_1_1297 ec53995_4549_1_1343 (ec53995_4549_1_3595 p η C f)

private theorem ec53995_4549_1_3649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_522) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_522 (ec53995_4549_1_1426 p) (ec53995_4549_1_2310 p η C f) (ec53995_4549_1_3596 p η C f)

private theorem ec53995_4549_1_3650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_510) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_510 (ec53995_4549_1_1426 p) (ec53995_4549_1_2311 p η C f) (ec53995_4549_1_3598 p η C f)

private theorem ec53995_4549_1_3651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_510) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_510 (ec53995_4549_1_1426 p) (ec53995_4549_1_2311 p η C f) (ec53995_4549_1_3598 p η C f)

private theorem ec53995_4549_1_3652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_510 (ec53995_4549_1_2311 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_510 (ec53995_4549_1_1426 p) (ec53995_4549_1_2311 p η C f) (ec53995_4549_1_3598 p η C f)

private theorem ec53995_4549_1_3653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_522) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_522 (ec53995_4549_1_1426 p) (ec53995_4549_1_2310 p η C f) (ec53995_4549_1_3596 p η C f)

private theorem ec53995_4549_1_3654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_522 (ec53995_4549_1_2310 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_522 (ec53995_4549_1_1426 p) (ec53995_4549_1_2310 p η C f) (ec53995_4549_1_3596 p η C f)

private theorem ec53995_4549_1_3673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1595 ec53995_4549_1_1766) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2917 p (ec53995_4549_1_3285 p)

private theorem ec53995_4549_1_3674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1494 → @LT.lt Real Real.instLT (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1332 ec53995_4549_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2579 p η C f (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) ec53995_4549_1_1332 ec53995_4549_1_1494 (ec53995_4549_1_3640 p η C f)

private theorem ec53995_4549_1_3675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1485 → @LT.lt Real Real.instLT (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1328 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2566 p η C f (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) ec53995_4549_1_1328 ec53995_4549_1_1485 (ec53995_4549_1_3639 p η C f)

private theorem ec53995_4549_1_3683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_966 p) ec53995_4549_1_1436 → @Eq Real (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1256 ec53995_4549_1_1436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) ec53995_4549_1_1256 ec53995_4549_1_1436 (ec53995_4549_1_3651 p η C f)

private theorem ec53995_4549_1_3684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_966 p) ec53995_4549_1_1448 → @Eq Real (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1243 ec53995_4549_1_1448) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) ec53995_4549_1_1243 ec53995_4549_1_1448 (ec53995_4549_1_3649 p η C f)

private theorem ec53995_4549_1_3687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1948 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_470) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_470 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2169 p C f) (ec53995_4549_1_3652 p η C f)

private theorem ec53995_4549_1_3688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1948 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_490) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_490 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2168 p C f) (ec53995_4549_1_3654 p η C f)

private theorem ec53995_4549_1_3689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1948 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_490) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_490 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2168 p C f) (ec53995_4549_1_3654 p η C f)

private theorem ec53995_4549_1_3690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_470 (ec53995_4549_1_2169 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_470 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2169 p C f) (ec53995_4549_1_3652 p η C f)

private theorem ec53995_4549_1_3691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1948 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_470) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_470 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2169 p C f) (ec53995_4549_1_3652 p η C f)

private theorem ec53995_4549_1_3692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_490 (ec53995_4549_1_2168 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_490 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2168 p C f) (ec53995_4549_1_3654 p η C f)

private theorem ec53995_4549_1_3720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_921 ec53995_4549_1_2021) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2877 p (ec53995_4549_1_3418 p)

private theorem ec53995_4549_1_3723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1519 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_396) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_396 (ec53995_4549_1_1519 p) (ec53995_4549_1_2094 p C f) (ec53995_4549_1_3690 p η C f)

private theorem ec53995_4549_1_3724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1519 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_400) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_400 (ec53995_4549_1_1519 p) (ec53995_4549_1_2095 p C f) (ec53995_4549_1_3692 p η C f)

private theorem ec53995_4549_1_3725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_1519 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_396) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_396 (ec53995_4549_1_1519 p) (ec53995_4549_1_2094 p C f) (ec53995_4549_1_3690 p η C f)

private theorem ec53995_4549_1_3726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_400 (ec53995_4549_1_2095 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_400 (ec53995_4549_1_1519 p) (ec53995_4549_1_2095 p C f) (ec53995_4549_1_3692 p η C f)

private theorem ec53995_4549_1_3727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_396 (ec53995_4549_1_2094 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_396 (ec53995_4549_1_1519 p) (ec53995_4549_1_2094 p C f) (ec53995_4549_1_3690 p η C f)

private theorem ec53995_4549_1_3728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1519 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_400) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_400 (ec53995_4549_1_1519 p) (ec53995_4549_1_2095 p C f) (ec53995_4549_1_3692 p η C f)

private theorem ec53995_4549_1_3729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1927 p η C f) ec53995_4549_1_1780 → @Eq Real (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_1927 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1207 ec53995_4549_1_1780) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_1927 p η C f) ec53995_4549_1_1207 ec53995_4549_1_1780 (ec53995_4549_1_3688 p η C f)

private theorem ec53995_4549_1_3730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1927 p η C f) ec53995_4549_1_1773 → @Eq Real (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_1927 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1229 ec53995_4549_1_1773) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_1927 p η C f) ec53995_4549_1_1229 ec53995_4549_1_1773 (ec53995_4549_1_3687 p η C f)

private theorem ec53995_4549_1_3732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)) (Nat.add ec53995_4549_1_1444 ec53995_4549_1_1461) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3253 p η C f (ec53995_4549_1_3103 p η C f)

private theorem ec53995_4549_1_3733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1782 p C f) (ec53995_4549_1_607 p η C f)) (Nat.add ec53995_4549_1_1439 ec53995_4549_1_1458) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3252 p η C f (ec53995_4549_1_3106 p η C f)

private theorem ec53995_4549_1_3734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2236 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2084 ec53995_4549_1_2236) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_2084 ec53995_4549_1_2236 Bool.true Bool.false (ec53995_4549_1_3720 p)

private theorem ec53995_4549_1_3739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1597 ec53995_4549_1_1742) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2964 p (ec53995_4549_1_3390 p)

private theorem ec53995_4549_1_3742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_289 (ec53995_4549_1_1963 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_289 (ec53995_4549_1_1393 p C f) (ec53995_4549_1_1963 p C f) (ec53995_4549_1_3726 p η C f)

private theorem ec53995_4549_1_3744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1393 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_289 (ec53995_4549_1_1393 p C f) (ec53995_4549_1_1963 p C f) (ec53995_4549_1_3726 p η C f)

private theorem ec53995_4549_1_3745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_315 (ec53995_4549_1_1965 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_315 (ec53995_4549_1_1393 p C f) (ec53995_4549_1_1965 p C f) (ec53995_4549_1_3727 p η C f)

private theorem ec53995_4549_1_3746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1468 p) ec53995_4549_1_1661 → @Eq Real (ec53995_4549_1_1519 p) (ec53995_4549_1_1468 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1187 ec53995_4549_1_1661) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_1519 p) (ec53995_4549_1_1468 p) ec53995_4549_1_1187 ec53995_4549_1_1661 (ec53995_4549_1_3728 p η C f)

private theorem ec53995_4549_1_3747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1468 p) ec53995_4549_1_1669 → @Eq Real (ec53995_4549_1_1519 p) (ec53995_4549_1_1468 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1175 ec53995_4549_1_1669) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2574 p η C f (ec53995_4549_1_1519 p) (ec53995_4549_1_1468 p) ec53995_4549_1_1175 ec53995_4549_1_1669 (ec53995_4549_1_3723 p η C f)

private theorem ec53995_4549_1_3748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1948 p η C f) ec53995_4549_1_1232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)) (Nat.add ec53995_4549_1_1172 ec53995_4549_1_1232) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2576 p η C f (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f) ec53995_4549_1_1172 ec53995_4549_1_1232 (ec53995_4549_1_3724 p η C f)

private theorem ec53995_4549_1_3749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1948 p η C f) ec53995_4549_1_1231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)) (Nat.add ec53995_4549_1_1176 ec53995_4549_1_1231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2572 p η C f (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f) ec53995_4549_1_1176 ec53995_4549_1_1231 (ec53995_4549_1_3725 p η C f)

private theorem ec53995_4549_1_3751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2033 ec53995_4549_1_2219) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2033 ec53995_4549_1_2219 Bool.true Bool.false (ec53995_4549_1_3739 p)

private theorem ec53995_4549_1_3758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec53995_4549_1_1393 p C f)) (Nat.mul (nat_lit 10000) ec53995_4549_1_1137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2568 p η C f (ec53995_4549_1_1393 p C f) ec53995_4549_1_1137 (nat_lit 10000) (ec53995_4549_1_3744 p η C f)

private theorem ec53995_4549_1_3759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1583 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_154 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1496 p C f) (ec53995_4549_1_3742 p η C f)

private theorem ec53995_4549_1_3760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1583 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_154 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1496 p C f) (ec53995_4549_1_3742 p η C f)

private theorem ec53995_4549_1_3762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_154 (ec53995_4549_1_1496 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_154 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1496 p C f) (ec53995_4549_1_3742 p η C f)

private theorem ec53995_4549_1_3763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_179 (ec53995_4549_1_1497 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_179 (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1497 p C f) (ec53995_4549_1_3745 p η C f)

private theorem ec53995_4549_1_3765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2083 ec53995_4549_1_2024) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3062 p (ec53995_4549_1_3383 p)

private theorem ec53995_4549_1_3766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_1636 ec53995_4549_1_1788) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3007 p (ec53995_4549_1_3489 p)

private theorem ec53995_4549_1_3769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2121 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1399 ec53995_4549_1_1909) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3465 p η C f (ec53995_4549_1_3024 p η C f)

private theorem ec53995_4549_1_3770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2121 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1383 ec53995_4549_1_1911) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3464 p η C f (ec53995_4549_1_3025 p η C f)

private theorem ec53995_4549_1_3772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1383 ec53995_4549_1_1911) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3770 p η C f (ec53995_4549_1_2123 p η C f)

private theorem ec53995_4549_1_3773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1399 ec53995_4549_1_1909) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3769 p η C f (ec53995_4549_1_2123 p η C f)

private theorem ec53995_4549_1_3778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_79 (ec53995_4549_1_613 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_79 (ec53995_4549_1_1067 p C f) (ec53995_4549_1_613 p) (ec53995_4549_1_3763 p η C f)

private theorem ec53995_4549_1_3780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_1067 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_75 (ec53995_4549_1_1067 p C f) (ec53995_4549_1_627 p) (ec53995_4549_1_3762 p η C f)

private theorem ec53995_4549_1_3783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_75 (ec53995_4549_1_627 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_75 (ec53995_4549_1_1067 p C f) (ec53995_4549_1_627 p) (ec53995_4549_1_3762 p η C f)

private theorem ec53995_4549_1_3786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1418 p C f) ec53995_4549_1_1168 → @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1082 ec53995_4549_1_1168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2567 p η C f (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) ec53995_4549_1_1082 ec53995_4549_1_1168 (ec53995_4549_1_3760 p η C f)

private theorem ec53995_4549_1_3803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_2050) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_2050 Bool.false (nat_lit 8191) (ec53995_4549_1_3773 p η C f)

private theorem ec53995_4549_1_3804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_2052) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_2052 Bool.false (nat_lit 8191) (ec53995_4549_1_3772 p η C f)

private theorem ec53995_4549_1_3815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_32 (ec53995_4549_1_112 p) ec53995_4549_1_365 (ec53995_4549_1_3783 p η C f)

private theorem ec53995_4549_1_3816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_32 ec53995_4549_1_365 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_32 (ec53995_4549_1_112 p) ec53995_4549_1_365 (ec53995_4549_1_3783 p η C f)

private theorem ec53995_4549_1_3817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f) ec53995_4549_1_6 ec53995_4549_1_397 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2562 p η C f ec53995_4549_1_6 (ec53995_4549_1_112 p) ec53995_4549_1_397 (ec53995_4549_1_3778 p η C f)

private theorem ec53995_4549_1_3818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_923 ec53995_4549_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2558 p η C f ec53995_4549_1_6 (ec53995_4549_1_112 p) ec53995_4549_1_397 (ec53995_4549_1_3778 p η C f)

private theorem ec53995_4549_1_3819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (ec53995_4549_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 ec53995_4549_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f ec53995_4549_1_6 (ec53995_4549_1_112 p) ec53995_4549_1_397 (ec53995_4549_1_3778 p η C f)

private theorem ec53995_4549_1_3820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_32 (ec53995_4549_1_112 p) ec53995_4549_1_365 (ec53995_4549_1_3783 p η C f)

private theorem ec53995_4549_1_3824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1583 p C f) ec53995_4549_1_1105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f)) (Nat.add ec53995_4549_1_1055 ec53995_4549_1_1105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2576 p η C f (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f) ec53995_4549_1_1055 ec53995_4549_1_1105 (ec53995_4549_1_3780 p η C f)

private theorem ec53995_4549_1_3831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_1966 ec53995_4549_1_2142) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3530 p (ec53995_4549_1_3072 p)

private theorem ec53995_4549_1_3841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1332 ec53995_4549_1_1494) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3674 p η C f (ec53995_4549_1_2861 p η C f)

private theorem ec53995_4549_1_3842 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1328 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3675 p η C f (ec53995_4549_1_2858 p η C f)

private theorem ec53995_4549_1_3848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17621302746702834852128358400)) (ec53995_4549_1_3816 p η C f)

private theorem ec53995_4549_1_3851 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_923 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2560 p η C f (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27524823060985877052395094016)) (ec53995_4549_1_3817 p η C f)

private theorem ec53995_4549_1_3853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53995_4549_1_112 p))) (Nat.mul (nat_lit 8) ec53995_4549_1_1023) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2578 p η C f (ec53995_4549_1_112 p) ec53995_4549_1_1023 (nat_lit 8) (ec53995_4549_1_3818 p η C f)

private theorem ec53995_4549_1_3854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53995_4549_1_112 p))) (Nat.mul (nat_lit 8) ec53995_4549_1_1007) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2573 p η C f (ec53995_4549_1_112 p) ec53995_4549_1_1007 (nat_lit 8) (ec53995_4549_1_3820 p η C f)

private theorem ec53995_4549_1_3855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) ec53995_4549_1_2315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2186 p ec53995_4549_1_2264 ec53995_4549_1_2315 Bool.true Bool.false (ec53995_4549_1_3831 p)

private theorem ec53995_4549_1_3856 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_1426 p) ec53995_4549_1_1270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)) (Nat.add ec53995_4549_1_1025 ec53995_4549_1_1270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2576 p η C f (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p) ec53995_4549_1_1025 ec53995_4549_1_1270 (ec53995_4549_1_3815 p η C f)

private theorem ec53995_4549_1_3857 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (ec53995_4549_1_1426 p) ec53995_4549_1_1260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)) (Nat.add ec53995_4549_1_1004 ec53995_4549_1_1260) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2572 p η C f (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p) ec53995_4549_1_1004 ec53995_4549_1_1260 (ec53995_4549_1_3819 p η C f)

private theorem ec53995_4549_1_3866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2074 ec53995_4549_1_2031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3510 p (ec53995_4549_1_3185 p)

private theorem ec53995_4549_1_3874 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2234 ec53995_4549_1_2258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2234 ec53995_4549_1_2258 Bool.false Bool.false (ec53995_4549_1_3866 p)

private theorem ec53995_4549_1_3875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add (nat_lit 0) ec53995_4549_1_977) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2579 p η C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_977 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2563 p η C f)) (ec53995_4549_1_3851 p η C f)

private theorem ec53995_4549_1_3876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add (nat_lit 0) ec53995_4549_1_962) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2566 p η C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_962 (ec53995_4549_1_2565 p η C f) (ec53995_4549_1_3848 p η C f)

private theorem ec53995_4549_1_3877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add (nat_lit 0) ec53995_4549_1_962) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3876 p η C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_3878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add (nat_lit 0) ec53995_4549_1_977) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3875 p η C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_3882 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2053 ec53995_4549_1_2038) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3038 p (ec53995_4549_1_3673 p)

private theorem ec53995_4549_1_3886 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 6881205765246469262427553791)) ec53995_4549_1_1019) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1019 Bool.true (nat_lit 6881205765246469262427553791) (ec53995_4549_1_3878 p η C f)

private theorem ec53995_4549_1_3887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 4405325686675708712629305343)) ec53995_4549_1_1012) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1012 Bool.true (nat_lit 4405325686675708712629305343) (ec53995_4549_1_3877 p η C f)

private theorem ec53995_4549_1_3893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_1997 ec53995_4549_1_2076) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3324 p (ec53995_4549_1_3507 p)

private theorem ec53995_4549_1_3900 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_1823 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1066 ec53995_4549_1_1823) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_1066 ec53995_4549_1_1823 Bool.true Bool.true (ec53995_4549_1_3886 p η C f)

private theorem ec53995_4549_1_3901 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_1820 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1070 ec53995_4549_1_1820) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_1070 ec53995_4549_1_1820 Bool.true Bool.true (ec53995_4549_1_3887 p η C f)

private theorem ec53995_4549_1_3902 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2218 ec53995_4549_1_2222) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2218 ec53995_4549_1_2222 Bool.false Bool.false (ec53995_4549_1_3893 p)

private theorem ec53995_4549_1_3903 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_2131 ec53995_4549_1_2101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3542 p (ec53995_4549_1_3331 p)

private theorem ec53995_4549_1_3906 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1361 ec53995_4549_1_1397) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3531 p η C f (ec53995_4549_1_3360 p η C f)

private theorem ec53995_4549_1_3907 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1362 ec53995_4549_1_1375) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3532 p η C f (ec53995_4549_1_3361 p η C f)

private theorem ec53995_4549_1_3926 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1433 p η) (ec53995_4549_1_1344 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1890 ec53995_4549_1_1348) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3517 p η C f (ec53995_4549_1_3472 p η C f)

private theorem ec53995_4549_1_3927 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1433 p η) (ec53995_4549_1_1344 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1888 ec53995_4549_1_1364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3516 p η C f (ec53995_4549_1_3471 p η C f)

private theorem ec53995_4549_1_3928 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1888 ec53995_4549_1_1364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3927 p η C f (ec53995_4549_1_1346 p η)

private theorem ec53995_4549_1_3929 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1890 ec53995_4549_1_1348) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3926 p η C f (ec53995_4549_1_1346 p η)

private theorem ec53995_4549_1_3943 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_2042) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_2042 Bool.false (nat_lit 8191) (ec53995_4549_1_3928 p η C f)

private theorem ec53995_4549_1_3944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_2041) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_2041 Bool.false (nat_lit 8191) (ec53995_4549_1_3929 p η C f)

private theorem ec53995_4549_1_3954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2079 ec53995_4549_1_2055) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3118 p (ec53995_4549_1_3766 p)

private theorem ec53995_4549_1_3957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1256 ec53995_4549_1_1436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3683 p η C f (ec53995_4549_1_3320 p η C f)

private theorem ec53995_4549_1_3958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1426 p) (ec53995_4549_1_966 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1243 ec53995_4549_1_1448) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3684 p η C f (ec53995_4549_1_3319 p η C f)

private theorem ec53995_4549_1_3961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_2056 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2047 ec53995_4549_1_2056) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_2047 ec53995_4549_1_2056 Bool.false Bool.false (ec53995_4549_1_3943 p η C f)

private theorem ec53995_4549_1_3962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_2058 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_2046 ec53995_4549_1_2058) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_2046 ec53995_4549_1_2058 Bool.false Bool.false (ec53995_4549_1_3944 p η C f)

private theorem ec53995_4549_1_3963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1243 ec53995_4549_1_1448) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3958 p η C f (ec53995_4549_1_1962 p)

private theorem ec53995_4549_1_3964 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1256 ec53995_4549_1_1436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3957 p η C f (ec53995_4549_1_1962 p)

private theorem ec53995_4549_1_3966 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2023 ec53995_4549_1_2108) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3504 p (ec53995_4549_1_3615 p)

private theorem ec53995_4549_1_3973 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (Nat.add (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec53995_4549_1_1023) ec53995_4549_1_1494)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3027 p η C f (ec53995_4549_1_3853 p η C f)

private theorem ec53995_4549_1_3974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (Nat.add (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) (Nat.mul (Nat.succ (nat_lit 1023)) (Nat.add (Nat.mul (nat_lit 8) ec53995_4549_1_1023) ec53995_4549_1_1494)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3973 p η C f (nat_lit 1023)

private theorem ec53995_4549_1_3975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3974 p η C f ((by decide +kernel))

private theorem ec53995_4549_1_3976 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27524823060985877052395094016) ec53995_4549_1_923 (ec53995_4549_1_2553 p η C f)) (Nat.add ec53995_4549_1_2534 ec53995_4549_1_2517) Bool.true → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3975 p η C f Bool.true

private theorem ec53995_4549_1_3977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2257 ec53995_4549_1_2256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_2257 ec53995_4549_1_2256 Bool.false Bool.false (ec53995_4549_1_3966 p)

private theorem ec53995_4549_1_3978 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1795) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1795 Bool.false (nat_lit 8191) (ec53995_4549_1_3963 p η C f)

private theorem ec53995_4549_1_3979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1794) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1794 Bool.false (nat_lit 8191) (ec53995_4549_1_3964 p η C f)

private theorem ec53995_4549_1_3980 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (Nat.add (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec53995_4549_1_1007) ec53995_4549_1_1485)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3032 p η C f (ec53995_4549_1_3854 p η C f)

private theorem ec53995_4549_1_3981 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (Nat.add (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) (Nat.mul (Nat.succ (nat_lit 1023)) (Nat.add (Nat.mul (nat_lit 8) ec53995_4549_1_1007) ec53995_4549_1_1485)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3980 p η C f (nat_lit 1023)

private theorem ec53995_4549_1_3982 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) s → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3981 p η C f ((by decide +kernel))

private theorem ec53995_4549_1_3983 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (Nat.add ec53995_4549_1_2535 ec53995_4549_1_2527) Bool.true → @LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3982 p η C f Bool.true

private theorem ec53995_4549_1_3993 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_383 p C f) (ec53995_4549_1_1891 p η C f)) (Nat.add ec53995_4549_1_1297 ec53995_4549_1_1343) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3644 p η C f (ec53995_4549_1_3544 p η C f)

private theorem ec53995_4549_1_3994 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_383 p C f) (ec53995_4549_1_1891 p η C f)) (Nat.add ec53995_4549_1_1285 ec53995_4549_1_1339) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3643 p η C f (ec53995_4549_1_3546 p η C f)

private theorem ec53995_4549_1_3995 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_2025 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1815 ec53995_4549_1_2025) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_1815 ec53995_4549_1_2025 Bool.false Bool.false (ec53995_4549_1_3979 p η C f)

private theorem ec53995_4549_1_3996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_2027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1812 ec53995_4549_1_2027) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_1812 ec53995_4549_1_2027 Bool.false Bool.false (ec53995_4549_1_3978 p η C f)

private theorem ec53995_4549_1_4031 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_1864 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1340 ec53995_4549_1_1857) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3592 p η C f (ec53995_4549_1_3733 p η C f)

private theorem ec53995_4549_1_4032 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_1864 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1334 ec53995_4549_1_1858) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3591 p η C f (ec53995_4549_1_3732 p η C f)

private theorem ec53995_4549_1_4034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1334 ec53995_4549_1_1858) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4032 p η C f (ec53995_4549_1_1865 p η C f)

private theorem ec53995_4549_1_4035 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1340 ec53995_4549_1_1857) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4031 p η C f (ec53995_4549_1_1865 p η C f)

private theorem ec53995_4549_1_4047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_2013) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_2013 Bool.false (nat_lit 8191) (ec53995_4549_1_4035 p η C f)

private theorem ec53995_4549_1_4048 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_2016) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_2016 Bool.false (nat_lit 8191) (ec53995_4549_1_4034 p η C f)

private theorem ec53995_4549_1_4054 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2033 ec53995_4549_1_2219) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3751 p (ec53995_4549_1_3614 p)

private theorem ec53995_4549_1_4067 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) ec53995_4549_1_2420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2363 ec53995_4549_1_2420) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2252 p ec53995_4549_1_2363 ec53995_4549_1_2420 Bool.true Bool.false (ec53995_4549_1_4054 p)

private theorem ec53995_4549_1_4074 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)) (Nat.add ec53995_4549_1_1172 ec53995_4549_1_1232) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3748 p η C f (ec53995_4549_1_3689 p η C f)

private theorem ec53995_4549_1_4075 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1519 p) (ec53995_4549_1_1948 p η C f)) (Nat.add ec53995_4549_1_1176 ec53995_4549_1_1231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3749 p η C f (ec53995_4549_1_3691 p η C f)

private theorem ec53995_4549_1_4087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2084 ec53995_4549_1_2236) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3734 p (ec53995_4549_1_3765 p)

private theorem ec53995_4549_1_4088 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2563 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)) (Nat.add ec53995_4549_1_1004 ec53995_4549_1_1260) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3857 p η C f (ec53995_4549_1_3650 p η C f)

private theorem ec53995_4549_1_4089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_112 p) (ec53995_4549_1_1426 p)) (Nat.add ec53995_4549_1_1025 ec53995_4549_1_1270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3856 p η C f (ec53995_4549_1_3653 p η C f)

private theorem ec53995_4549_1_4093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) ec53995_4549_1_2427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2286 p ec53995_4549_1_2382 ec53995_4549_1_2427 Bool.true Bool.false (ec53995_4549_1_4087 p)

private theorem ec53995_4549_1_4101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1583 p C f) (ec53995_4549_1_1418 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1082 ec53995_4549_1_1168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3786 p η C f (ec53995_4549_1_3758 p η C f)

private theorem ec53995_4549_1_4104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1082 ec53995_4549_1_1168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4101 p η C f (ec53995_4549_1_2391 p C f)

private theorem ec53995_4549_1_4106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2086 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1505 ec53995_4549_1_1705) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2810 p η C f (ec53995_4549_1_4074 p η C f)

private theorem ec53995_4549_1_4107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2086 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1501 ec53995_4549_1_1708) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2811 p η C f (ec53995_4549_1_4075 p η C f)

private theorem ec53995_4549_1_4108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1505 ec53995_4549_1_1705) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4106 p η C f (ec53995_4549_1_2085 p η C f)

private theorem ec53995_4549_1_4109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1501 ec53995_4549_1_1708) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4107 p η C f (ec53995_4549_1_2085 p η C f)

private theorem ec53995_4549_1_4112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1067 p C f) (ec53995_4549_1_1583 p C f)) (Nat.add ec53995_4549_1_1055 ec53995_4549_1_1105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3824 p η C f (ec53995_4549_1_3759 p η C f)

private theorem ec53995_4549_1_4114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1667) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1667 Bool.false (nat_lit 8191) (ec53995_4549_1_4104 p η C f)

private theorem ec53995_4549_1_4116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1990) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1990 Bool.false (nat_lit 8191) (ec53995_4549_1_4109 p η C f)

private theorem ec53995_4549_1_4117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1989) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1989 Bool.false (nat_lit 8191) (ec53995_4549_1_4108 p η C f)

private theorem ec53995_4549_1_4119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_1916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1994 ec53995_4549_1_1916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_1994 ec53995_4549_1_1916 Bool.false Bool.false (ec53995_4549_1_4116 p η C f)

private theorem ec53995_4549_1_4120 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_1914 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1995 ec53995_4549_1_1914) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_1995 ec53995_4549_1_1914 Bool.false Bool.false (ec53995_4549_1_4117 p η C f)

private theorem ec53995_4549_1_4130 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2178 p) (Nat.add ec53995_4549_1_2264 ec53995_4549_1_2315) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3855 p (ec53995_4549_1_3903 p)

private theorem ec53995_4549_1_4132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_1927 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1207 ec53995_4549_1_1780) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3729 p η C f (ec53995_4549_1_3994 p η C f)

private theorem ec53995_4549_1_4133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_1927 p η C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1229 ec53995_4549_1_1773) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3730 p η C f (ec53995_4549_1_3993 p η C f)

private theorem ec53995_4549_1_4134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1207 ec53995_4549_1_1780) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4132 p η C f (ec53995_4549_1_1924 p η C f)

private theorem ec53995_4549_1_4135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1229 ec53995_4549_1_1773) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4133 p η C f (ec53995_4549_1_1924 p η C f)

private theorem ec53995_4549_1_4138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1961) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1961 Bool.false (nat_lit 8191) (ec53995_4549_1_4135 p η C f)

private theorem ec53995_4549_1_4139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1960) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1960 Bool.false (nat_lit 8191) (ec53995_4549_1_4134 p η C f)

private theorem ec53995_4549_1_4140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2241 p) (Nat.add ec53995_4549_1_2218 ec53995_4549_1_2222) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3902 p (ec53995_4549_1_3882 p)

private theorem ec53995_4549_1_4141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_2046 ec53995_4549_1_2058) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3962 p η C f (ec53995_4549_1_3804 p η C f)

private theorem ec53995_4549_1_4142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2047 ec53995_4549_1_2056) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3961 p η C f (ec53995_4549_1_3803 p η C f)

private theorem ec53995_4549_1_4146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_2161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1969 ec53995_4549_1_2161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_1969 ec53995_4549_1_2161 Bool.false Bool.false (ec53995_4549_1_4138 p η C f)

private theorem ec53995_4549_1_4147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_2162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1967 ec53995_4549_1_2162) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_1967 ec53995_4549_1_2162 Bool.false Bool.false (ec53995_4549_1_4139 p η C f)

private theorem ec53995_4549_1_4152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1782 p C f) (ec53995_4549_1_1854 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1443 ec53995_4549_1_1620) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3257 p η C f (ec53995_4549_1_4112 p η C f)

private theorem ec53995_4549_1_4155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1443 ec53995_4549_1_1620) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4152 p η C f (ec53995_4549_1_2472 p C f)

private theorem ec53995_4549_1_4161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1943) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1943 Bool.false (nat_lit 8191) (ec53995_4549_1_4155 p η C f)

private theorem ec53995_4549_1_4162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4549_1_668 p) (ec53995_4549_1_1419 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2912 p (ec53995_4549_1_4130 p)

private theorem ec53995_4549_1_4164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_1690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1952 ec53995_4549_1_1690) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_1952 ec53995_4549_1_1690 Bool.false Bool.false (ec53995_4549_1_4161 p η C f)

private theorem ec53995_4549_1_4165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4549_1_989 p) (ec53995_4549_1_638 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4549_1_989 p) (ec53995_4549_1_638 p)) (ec53995_4549_1_1419 p) (ec53995_4549_1_668 p) (ec53995_4549_1_63 (nat_lit 14) (nat_lit 0) (ec53995_4549_1_937 p) (ec53995_4549_1_638 p) (ec53995_4549_1_2431 p)) (ec53995_4549_1_4162 p)

private theorem ec53995_4549_1_4166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4549_1_638 p) (ec53995_4549_1_989 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4549_1_989 p) (ec53995_4549_1_638 p) (ec53995_4549_1_4165 p)

private theorem ec53995_4549_1_4168 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1519 p) (ec53995_4549_1_1468 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1175 ec53995_4549_1_1669) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3747 p η C f (ec53995_4549_1_4088 p η C f)

private theorem ec53995_4549_1_4169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1519 p) (ec53995_4549_1_1468 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1187 ec53995_4549_1_1661) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3746 p η C f (ec53995_4549_1_4089 p η C f)

private theorem ec53995_4549_1_4170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1175 ec53995_4549_1_1669) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4168 p η C f (ec53995_4549_1_1482 p)

private theorem ec53995_4549_1_4171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1187 ec53995_4549_1_1661) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4169 p η C f (ec53995_4549_1_1482 p)

private theorem ec53995_4549_1_4172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2257 ec53995_4549_1_2256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3977 p (ec53995_4549_1_3954 p)

private theorem ec53995_4549_1_4173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1904) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1904 Bool.false (nat_lit 8191) (ec53995_4549_1_4170 p η C f)

private theorem ec53995_4549_1_4174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1903) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1903 Bool.false (nat_lit 8191) (ec53995_4549_1_4171 p η C f)

private theorem ec53995_4549_1_4181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1815 ec53995_4549_1_2025) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3995 p η C f (ec53995_4549_1_4048 p η C f)

private theorem ec53995_4549_1_4182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1812 ec53995_4549_1_2027) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3996 p η C f (ec53995_4549_1_4047 p η C f)

private theorem ec53995_4549_1_4187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1521 ec53995_4549_1_1451) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3572 p η C f (ec53995_4549_1_4166 p)

private theorem ec53995_4549_1_4189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ (nat_lit 8191)) ec53995_4549_1_1889) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f ec53995_4549_1_1889 Bool.true (nat_lit 8191) (ec53995_4549_1_4187 p η C f)

private theorem ec53995_4549_1_4212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1952 ec53995_4549_1_1690) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4164 p η C f (ec53995_4549_1_4114 p η C f)

private theorem ec53995_4549_1_4215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_2167 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_2120 ec53995_4549_1_2167) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_2120 ec53995_4549_1_2167 Bool.false Bool.true (ec53995_4549_1_4212 p η C f)

private theorem ec53995_4549_1_4216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2276 p) (Nat.add ec53995_4549_1_2382 ec53995_4549_1_2427) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_4093 p (ec53995_4549_1_4172 p)

private theorem ec53995_4549_1_4219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1994 ec53995_4549_1_1916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4119 p η C f (ec53995_4549_1_4173 p η C f)

private theorem ec53995_4549_1_4220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1995 ec53995_4549_1_1914) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4120 p η C f (ec53995_4549_1_4174 p η C f)

private theorem ec53995_4549_1_4222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) ec53995_4549_1_2305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2172 ec53995_4549_1_2305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f ec53995_4549_1_2172 ec53995_4549_1_2305 Bool.false Bool.false (ec53995_4549_1_4219 p η C f)

private theorem ec53995_4549_1_4223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_2306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_2171 ec53995_4549_1_2306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_2171 ec53995_4549_1_2306 Bool.false Bool.false (ec53995_4549_1_4220 p η C f)

private theorem ec53995_4549_1_4228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4549_1_1124 p) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3425 p (ec53995_4549_1_4216 p)

private theorem ec53995_4549_1_4229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), ec53995_4549_1_845 p (ec53995_4549_1_673 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53995_4549_1_845 p (ec53995_4549_1_673 p)) (ec53995_4549_1_877 p) (ec53995_4549_1_1124 p) (ec53995_4549_1_958 p (ec53995_4549_1_638 p) (ec53995_4549_1_2580 p)) (ec53995_4549_1_4228 p)

private theorem ec53995_4549_1_4230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4549_1_673 p) (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_861 p (ec53995_4549_1_673 p) (ec53995_4549_1_4229 p)

private theorem ec53995_4549_1_4270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1967 ec53995_4549_1_2162) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4147 p η C f (ec53995_4549_1_4182 p η C f)

private theorem ec53995_4549_1_4271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_1969 ec53995_4549_1_2161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4146 p η C f (ec53995_4549_1_4181 p η C f)

private theorem ec53995_4549_1_4273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1532 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3192 p η C f (ec53995_4549_1_4230 p)

private theorem ec53995_4549_1_4275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 1023)) ec53995_4549_1_1912) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1912 Bool.true (nat_lit 1023) (ec53995_4549_1_4273 p η C f)

private theorem ec53995_4549_1_4299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_2171 ec53995_4549_1_2306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4223 p η C f (ec53995_4549_1_4270 p η C f)

private theorem ec53995_4549_1_4300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add ec53995_4549_1_2172 ec53995_4549_1_2305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4222 p η C f (ec53995_4549_1_4271 p η C f)

private theorem ec53995_4549_1_4341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53995_4549_1_252 p C f)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_344 p C f

private theorem ec53995_4549_1_4344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_438 p C f) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_438 p C f) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_484 p C f

private theorem ec53995_4549_1_4345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_41 (ec53995_4549_1_691 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2037 p η C f

private theorem ec53995_4549_1_4346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2571 p η C f

private theorem ec53995_4549_1_4347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1467 p η C f

private theorem ec53995_4549_1_4348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2570 p η C f

private theorem ec53995_4549_1_4353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1480 p η C f

private theorem ec53995_4549_1_4354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2575 p η C f

private theorem ec53995_4549_1_4355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2569 p η C f

private theorem ec53995_4549_1_4357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1473 p η C f

private theorem ec53995_4549_1_4358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), Not (@LE.le Real Real.instLE (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_1433 p η)) → @LT.lt Real Real.instLT (ec53995_4549_1_1433 p η) (ec53995_4549_1_2132 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (h : Not (@LE.le Real Real.instLE (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_1433 p η))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_1433 p η) h

private theorem ec53995_4549_1_4361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_438 p C f) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_438 p C f) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4344 p C f

private theorem ec53995_4549_1_4364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4357 p η C f

private theorem ec53995_4549_1_4368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4355 p η C f

private theorem ec53995_4549_1_4369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4353 p η C f

private theorem ec53995_4549_1_4370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4347 p η C f

private theorem ec53995_4549_1_4371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_41 (ec53995_4549_1_691 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4345 p η C f

private theorem ec53995_4549_1_4373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4354 p η C f

private theorem ec53995_4549_1_4378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_438 p C f) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_438 p C f) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4361 p C f

private theorem ec53995_4549_1_4379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_41 (ec53995_4549_1_691 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4371 p η C f

private theorem ec53995_4549_1_4381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4369 p η C f

private theorem ec53995_4549_1_4382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4368 p η C f

private theorem ec53995_4549_1_4384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4370 p η C f

private theorem ec53995_4549_1_4385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1406 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4364 p η C f

private theorem ec53995_4549_1_4387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2563 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4373 p η C f

private theorem ec53995_4549_1_4389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4346 p η C f

private theorem ec53995_4549_1_4390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4348 p η C f

private theorem ec53995_4549_1_4391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4389 p η C f

private theorem ec53995_4549_1_4392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4390 p η C f

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Width available exceeds anchor + initial split overhead + total run charge +
final loss (log number of cells). -/
theorem width_with_charge_q846_oai [Fintype C] [DecidableEq C] {t : C → ℝ}
    (hη : 0 ≤ η) {f : Expr C (Letter p.B)} (hf : IsCorrection p t f) :
    p.B + overhead p + charge p η f + (p.B : ℝ) ^ 4 ≤
      ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 := by
  have hmd : p.m ≤ p.d := by exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) (ec53995_4367_1_269 p)))
  have hc : (f.deg Letter.cost : ℝ) ≤ (p.d : ℝ) - p.m := by exact_mod_cast hf.cost
  unfold charge splitCharge overhead Q
  rw [log_exp]
  exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_1433 p η)) fun (h : Not (@LE.le Real Real.instLE (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_1433 p η))) ↦ ec53995_4549_1_871 p (ec53995_4549_1_4356 p η C f) (fun (h_1 : ec53995_4549_1_845 p (ec53995_4549_1_4356 p η C f)) ↦ ec53995_4549_1_4268_q846 p C ec_h0 ec_h1 t f hf fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p)) ↦ ec53995_4549_1_2244 p (Nat.add ec53995_4549_1_2363 ec53995_4549_1_2420) (ec53995_4549_1_4067 p (ec53995_4549_1_3874 p (ec53995_4549_1_3162 p (ec53995_4549_1_3316 p (ec53995_4549_1_2351 p (ec53995_4549_1_3068 p (ec53995_4549_1_2583 p (ec53995_4549_1_3976 p η C f (ec53995_4549_1_4387 p η C f ec53995_4549_1_2534 ec53995_4549_1_2517 Bool.true Bool.true (ec53995_4549_1_4387 p η C f ec53995_4549_1_2359 ec53995_4549_1_2405 Bool.true Bool.false (ec53995_4549_1_4387 p η C f ec53995_4549_1_1971 ec53995_4549_1_2232 Bool.true Bool.false (ec53995_4549_1_3900 p η C f (ec53995_4549_1_4382 p η C f ec53995_4549_1_1809 Bool.true (nat_lit 8191) (ec53995_4549_1_3906 p η C f (ec53995_4549_1_4358 p η C f h)))) (ec53995_4549_1_4142 p η C f)) (ec53995_4549_1_4300 p η C f)) (ec53995_4549_1_4310_q846 p η C f (ec53995_4549_1_4387 p η C f ec53995_4549_1_2124 ec53995_4549_1_2217 Bool.true Bool.true (ec53995_4549_1_4387 p η C f ec53995_4549_1_1880 ec53995_4549_1_1804 Bool.false Bool.true (ec53995_4549_1_4382 p η C f ec53995_4549_1_1873 Bool.false (nat_lit 8191) (ec53995_4549_1_3616 p η C f (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe η (ec53995_4549_1_4377 p C f) (ec53995_4549_1_558 p) (ec53995_4549_1_4383 p η C f) (ec53995_4549_1_4375 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4549_1_209 η (ec53995_4549_1_4377 p C f)) (ec53995_4549_1_4383 p η C f) (ec53995_4549_1_4386 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge η (ec53995_4549_1_4377 p C f) (ec53995_4549_1_494 η) (ec53995_4549_1_4376 p C f) (ec53995_4549_1_4386 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (ec53995_4549_1_4378 p C f) (ec53995_4549_1_233 η (ec53995_4549_1_4376 p C f) (ec53995_4549_1_4376 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4549_1_4376 p C f)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4549_1_4377 p C f) η (ec53995_4549_1_4376 p C f) (ec53995_4549_1_494 η) (ec53995_4549_1_4386 p η C f) (ec53995_4549_1_4378 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR η (ec53995_4549_1_4376 p C f) ec53995_4549_1_146 (ec53995_4549_1_4376 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4549_1_4376 p C f))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4549_1_209 η (ec53995_4549_1_558 p)) (ec53995_4549_1_4375 p η) (ec53995_4549_1_4374 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge η (ec53995_4549_1_558 p) (ec53995_4549_1_494 η) (ec53995_4549_1_771 p) (ec53995_4549_1_4374 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (ec53995_4549_1_575 p) (ec53995_4549_1_233 η (ec53995_4549_1_771 p) (ec53995_4549_1_771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4549_1_771 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4549_1_558 p) η (ec53995_4549_1_771 p) (ec53995_4549_1_494 η) (ec53995_4549_1_4374 p η) (ec53995_4549_1_575 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR η (ec53995_4549_1_771 p) ec53995_4549_1_146 (ec53995_4549_1_771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4549_1_771 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe η OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le η OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53995_4549_1_4383 p η C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_4377 p C f) η).2.2.2.2.2.1 (ec53995_4549_1_4341 p C f)) (ec53995_4549_1_177 (ec53995_4549_1_1406 p η C f) ec53995_4549_1_800 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_4383 p η C f) (nat_lit 0) ec53995_4549_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_4380 p η C f)) (ec53995_4549_1_4381 p η C f (nat_lit 1) (ec53995_4549_1_4383 p η C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec53995_4549_1_4379 p η C f)) (nat_lit 7) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_4380 p η C f) ec53995_4549_1_388 ec53995_4549_1_605 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_4380 p η C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_838 p) (nat_lit 0) ec53995_4549_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_4380 p η C f)) (ec53995_4549_1_4385 p η C f ec53995_4549_1_41 (ec53995_4549_1_838 p) (ec53995_4549_1_4388 p η C f) (ec53995_4549_1_4384 p η C f)) (ec53995_4549_1_2580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_4380 p η C f) (ec53995_4549_1_838 p) (ec53995_4549_1_4356 p η C f) ec53995_4549_1_309 ec53995_4549_1_332 (ec53995_4549_1_4381 p η C f ec53995_4549_1_41 (ec53995_4549_1_838 p) (ec53995_4549_1_4388 p η C f) (ec53995_4549_1_4384 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_4380 p η C f) (ec53995_4549_1_4383 p η C f) ec53995_4549_1_174 (nat_lit 8) (ec53995_4549_1_4385 p η C f (nat_lit 1) (ec53995_4549_1_4383 p η C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec53995_4549_1_4379 p η C f))) h_1))))) hc))) (ec53995_4549_1_4323_q846 p η C ec_h0 ec_h1 t f hf)) (ec53995_4549_1_4337_q846 p η C ec_h0 ec_h1 t f hf (ec53995_4549_1_4387 p η C f ec53995_4549_1_1853 ec53995_4549_1_1897 Bool.true Bool.true (ec53995_4549_1_4382 p η C f ec53995_4549_1_1839 Bool.true (nat_lit 1023) (ec53995_4549_1_3841 p η C f h_2)) (ec53995_4549_1_4189 p η C f)))))))))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53995_4549_1_4356 p η C f) (ec53995_4549_1_838 p)) ↦ ec53995_4549_1_4269_q846 p C ec_h0 ec_h1 t f hf fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p)) ↦ ec53995_4549_1_2244 p (Nat.add ec53995_4549_1_2381 ec53995_4549_1_2407) (ec53995_4549_1_2252 p ec53995_4549_1_2381 ec53995_4549_1_2407 Bool.true Bool.false (ec53995_4549_1_2252 p ec53995_4549_1_2100 ec53995_4549_1_2219 Bool.true Bool.false (ec53995_4549_1_2252 p ec53995_4549_1_1852 ec53995_4549_1_1742 Bool.false Bool.true (ec53995_4549_1_2351 p (ec53995_4549_1_3068 p (ec53995_4549_1_2583 p (ec53995_4549_1_3983 p η C f (ec53995_4549_1_4391 p η C f ec53995_4549_1_2535 ec53995_4549_1_2527 Bool.true Bool.true (ec53995_4549_1_4391 p η C f ec53995_4549_1_2360 ec53995_4549_1_2406 Bool.true Bool.false (ec53995_4549_1_4391 p η C f ec53995_4549_1_1972 ec53995_4549_1_2231 Bool.true Bool.false (ec53995_4549_1_3901 p η C f (ec53995_4549_1_4392 p η C f ec53995_4549_1_1808 Bool.true (nat_lit 8191) (ec53995_4549_1_3907 p η C f (ec53995_4549_1_4358 p η C f h)))) (ec53995_4549_1_4141 p η C f)) (ec53995_4549_1_4299 p η C f)) (ec53995_4549_1_4391 p η C f ec53995_4549_1_2357 ec53995_4549_1_2385 Bool.true Bool.true (ec53995_4549_1_4215 p η C f (ec53995_4549_1_4391 p η C f ec53995_4549_1_1512 ec53995_4549_1_2116 Bool.false Bool.true (ec53995_4549_1_4392 p η C f ec53995_4549_1_1495 Bool.false (nat_lit 8191) (ec53995_4549_1_3124 p η C f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_558 p) η).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_4343 p C f) (ec53995_4549_1_558 p) (ec53995_4549_1_4341 p C f) hc) hη))) (ec53995_4549_1_4297_q846 p η C f))) (ec53995_4549_1_4391 p η C f ec53995_4549_1_2130 ec53995_4549_1_2221 Bool.true Bool.true (ec53995_4549_1_4391 p η C f ec53995_4549_1_1896 ec53995_4549_1_1802 Bool.true Bool.true (ec53995_4549_1_4392 p η C f ec53995_4549_1_1886 Bool.true (nat_lit 1023) (ec53995_4549_1_3589 p η C f h_1)) (ec53995_4549_1_4324_q846 p η C ec_h0 ec_h1 t f hf)) (ec53995_4549_1_4338_q846 p η C ec_h0 ec_h1 t f hf (ec53995_4549_1_4391 p η C f ec53995_4549_1_1849 ec53995_4549_1_1926 Bool.true Bool.true (ec53995_4549_1_4392 p η C f ec53995_4549_1_1841 Bool.true (nat_lit 1023) (ec53995_4549_1_3842 p η C f h_2)) (ec53995_4549_1_4275 p η C f)))))))))) (ec53995_4549_1_3390 p)) (ec53995_4549_1_3614 p)) (ec53995_4549_1_4140 p)) ((by decide +kernel))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_with_charge_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_with_charge_q846_oai
