-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.ec11169_2319_1_3482_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:05.979978+00:00
-- url     : https://prove2.me/submissions/0a88217a-bed4-40c5-ae80-22622021b2a0

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a0.hex_31.Def_OAIQ846ER021
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

local infixl:65 " +ₗ " => RealTerm.add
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

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

theorem natEq (a b : ℕ) (h : a = b) : (a : ℝ) = b := by rw [h]

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

private theorem ec11169_2319_1_88 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec11169_2319_1_35 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec11169_2319_1_35

private theorem ec11169_2319_1_98 :
    ∀ (C : Nat), @Eq Real (ec11169_2319_1_67 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec11169_2319_1_67 C)

private theorem ec11169_2319_1_110 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c_pos K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_129 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62

private theorem ec11169_2319_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec11169_2319_1_95) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec11169_2319_1_95 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec11169_2319_1_95

private theorem ec11169_2319_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_104) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec11169_2319_1_104

private theorem ec11169_2319_1_154 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec11169_2319_1_113

private theorem ec11169_2319_1_155 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec11169_2319_1_113

private theorem ec11169_2319_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_108), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 s ec11169_2319_1_108 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec11169_2319_1_108

private theorem ec11169_2319_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec11169_2319_1_113

private theorem ec11169_2319_1_171 :
    ∀ (C : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec11169_2319_1_85)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast C) (@Nat.cast Real Real.instNatCast ec11169_2319_1_85)) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add C ec11169_2319_1_85

private theorem ec11169_2319_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec11169_2319_1_108

private theorem ec11169_2319_1_178 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_104), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 s ec11169_2319_1_104 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec11169_2319_1_104

private theorem ec11169_2319_1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec11169_2319_1_108

private theorem ec11169_2319_1_183 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_113), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 s ec11169_2319_1_113 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec11169_2319_1_113

private theorem ec11169_2319_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_104) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec11169_2319_1_104

private theorem ec11169_2319_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_104) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec11169_2319_1_104

private theorem ec11169_2319_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec11169_2319_1_108

private theorem ec11169_2319_1_198 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_113) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 24) ec11169_2319_1_113 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec11169_2319_1_113

private theorem ec11169_2319_1_206 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_108) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec11169_2319_1_108 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec11169_2319_1_108

private theorem ec11169_2319_1_208 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_104) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3400) ec11169_2319_1_104 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec11169_2319_1_104

private theorem ec11169_2319_1_234 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3125) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 3125) (nat_lit 5) (nat_lit 5) ((by decide +kernel))

private theorem ec11169_2319_1_258 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s ec11169_2319_1_177 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_282 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_294 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s ec11169_2319_1_158 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_299 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_320 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28) ec11169_2319_1_158 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_323 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_325 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec11169_2319_1_177 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_339 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_356 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec11169_2319_1_95) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec11169_2319_1_95 (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa) (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J_large sa)

private theorem ec11169_2319_1_450 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3125) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100000) (nat_lit 5) (nat_lit 2) (nat_lit 3125) ((by decide +kernel)) ((by decide +kernel))

private theorem ec11169_2319_1_457 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec11169_2319_1_540 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 → @LE.le Real Real.instLE ec11169_2319_1_65 ec11169_2319_1_354 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 ec11169_2319_1_354

private theorem ec11169_2319_1_555 :
    ∀ (C : Nat), @Eq Real (ec11169_2319_1_545 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec11169_2319_1_545 C)

private theorem ec11169_2319_1_578 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_354 → @LE.le Real Real.instLE ec11169_2319_1_354 (ec11169_2319_1_150 sa) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_150 sa) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_354 (ec11169_2319_1_150 sa)

private theorem ec11169_2319_1_582 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2319_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec11169_2319_1_214 Bool.false (nat_lit 100000) (nat_lit 1) ec11169_2319_1_133

private theorem ec11169_2319_1_598 :
    @LE.le Real Real.instLE ec11169_2319_1_591 ec11169_2319_1_591 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec11169_2319_1_591

private theorem ec11169_2319_1_610 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec11169_2319_1_591

private theorem ec11169_2319_1_616 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 n x → @LT.lt Real Real.instLT ec11169_2319_1_591 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec11169_2319_1_591

private theorem ec11169_2319_1_617 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec11169_2319_1_591 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec11169_2319_1_591) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec11169_2319_1_591) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec11169_2319_1_591 (nat_lit 1048576)

private theorem ec11169_2319_1_618 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 → @LT.lt Real Real.instLT ec11169_2319_1_591 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591

private theorem ec11169_2319_1_653 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec11169_2319_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec11169_2319_1_127)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec11169_2319_1_216 ec11169_2319_1_127 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec11169_2319_1_85)

private theorem ec11169_2319_1_656 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec11169_2319_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100000) ec11169_2319_1_127)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec11169_2319_1_214 ec11169_2319_1_127 Bool.false (nat_lit 100000) (nat_lit 0) ec11169_2319_1_133

private theorem ec11169_2319_1_657 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574 ec11169_2319_1_113 ec11169_2319_1_574 :=
  ec11169_2319_1_183 ec11169_2319_1_574

private theorem ec11169_2319_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_113 d) :=
  ec11169_2319_1_155 ec11169_2319_1_574

private theorem ec11169_2319_1_670 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573 ec11169_2319_1_113 ec11169_2319_1_573 :=
  ec11169_2319_1_183 ec11169_2319_1_573

private theorem ec11169_2319_1_679 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_113 d) :=
  ec11169_2319_1_154 ec11169_2319_1_573

private theorem ec11169_2319_1_680 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_113 d) :=
  ec11169_2319_1_155 ec11169_2319_1_573

private theorem ec11169_2319_1_683 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_113 d) :=
  ec11169_2319_1_154 ec11169_2319_1_574

private theorem ec11169_2319_1_716 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2319_1_697 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_718 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE y (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2319_1_697 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_720 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE x (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2319_1_697 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_721 :
    ∀ (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_717 C) → @LE.le Real Real.instLE y (ec11169_2319_1_717 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2319_1_717 C)

private theorem ec11169_2319_1_722 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_697 K ec_h0 ec_h1 Q)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_697 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 1048576)

private theorem ec11169_2319_1_724 :
    ∀ (C : Nat), @LE.le Real Real.instLE (ec11169_2319_1_717 C) (ec11169_2319_1_717 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2319_1_717 C)

private theorem ec11169_2319_1_728 :
    ∀ (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_717 C) → @LE.le Real Real.instLE x (ec11169_2319_1_717 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2319_1_717 C)

private theorem ec11169_2319_1_729 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec11169_2319_1_697 K ec_h0 ec_h1 Q) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_731 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_735 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) n x → @LT.lt Real Real.instLT (ec11169_2319_1_697 K ec_h0 ec_h1 Q) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_744 :
    ∀ (C : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_717 C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_717 C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_717 C)) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2319_1_717 C) (nat_lit 1048576)

private theorem ec11169_2319_1_746 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2319_1_732 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_749 :
    ∀ (C : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_717 C) → @LT.lt Real Real.instLT (ec11169_2319_1_717 C) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_717 C)

private theorem ec11169_2319_1_752 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE x (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2319_1_732 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_753 :
    ∀ (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) n x → @LT.lt Real Real.instLT (ec11169_2319_1_717 C) x :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2319_1_717 C)

private theorem ec11169_2319_1_754 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE y (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2319_1_732 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_755 :
    ∀ (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2319_1_717 C)

private theorem ec11169_2319_1_758 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) n x → @LT.lt Real Real.instLT (ec11169_2319_1_732 K ec_h0 ec_h1 Q) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_759 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

private theorem ec11169_2319_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

private theorem ec11169_2319_1_773 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_732 K ec_h0 ec_h1 Q)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_732 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 1048576)

private theorem ec11169_2319_1_775 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 ec11169_2319_1_112 ec11169_2319_1_652 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

private theorem ec11169_2319_1_779 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec11169_2319_1_732 K ec_h0 ec_h1 Q) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_814 :
    @LE.le Real Real.instLE ec11169_2319_1_65 ec11169_2319_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2319_1_354 ec11169_2319_1_65 ec11169_2319_1_582

private theorem ec11169_2319_1_856 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_158 d) :=
  ec11169_2319_1_288 ec11169_2319_1_730

private theorem ec11169_2319_1_857 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_158 d) :=
  ec11169_2319_1_288 ec11169_2319_1_742

private theorem ec11169_2319_1_859 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_158 d) :=
  ec11169_2319_1_299 ec11169_2319_1_730

private theorem ec11169_2319_1_860 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 d t :=
  ec11169_2319_1_339 ec11169_2319_1_730

private theorem ec11169_2319_1_861 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_158 d) :=
  ec11169_2319_1_299 ec11169_2319_1_742

private theorem ec11169_2319_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 d t :=
  ec11169_2319_1_339 ec11169_2319_1_737

private theorem ec11169_2319_1_864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 ec11169_2319_1_158 ec11169_2319_1_742 :=
  ec11169_2319_1_294 ec11169_2319_1_742

private theorem ec11169_2319_1_865 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 ec11169_2319_1_158 ec11169_2319_1_737 :=
  ec11169_2319_1_294 ec11169_2319_1_737

private theorem ec11169_2319_1_867 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 d t :=
  ec11169_2319_1_339 ec11169_2319_1_742

private theorem ec11169_2319_1_868 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_158 d) :=
  ec11169_2319_1_288 ec11169_2319_1_737

private theorem ec11169_2319_1_870 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_158 d) :=
  ec11169_2319_1_299 ec11169_2319_1_737

private theorem ec11169_2319_1_872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 ec11169_2319_1_158 ec11169_2319_1_730 :=
  ec11169_2319_1_294 ec11169_2319_1_730

private theorem ec11169_2319_1_873 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_862 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_862

private theorem ec11169_2319_1_874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_858 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_858

private theorem ec11169_2319_1_877 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_858 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_858 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_858 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_858

private theorem ec11169_2319_1_883 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_862 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_862 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_862 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_862

private theorem ec11169_2319_1_884 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_871 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_871 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec11169_2319_1_871 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_871

private theorem ec11169_2319_1_888 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_871

private theorem ec11169_2319_1_906 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_104 d) :=
  ec11169_2319_1_184 ec11169_2319_1_827

private theorem ec11169_2319_1_907 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827 ec11169_2319_1_104 ec11169_2319_1_827 :=
  ec11169_2319_1_178 ec11169_2319_1_827

private theorem ec11169_2319_1_908 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816 ec11169_2319_1_104 ec11169_2319_1_816 :=
  ec11169_2319_1_178 ec11169_2319_1_816

private theorem ec11169_2319_1_909 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_104 d) :=
  ec11169_2319_1_185 ec11169_2319_1_827

private theorem ec11169_2319_1_911 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_104 d) :=
  ec11169_2319_1_184 ec11169_2319_1_816

private theorem ec11169_2319_1_913 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  ec11169_2319_1_190 ec11169_2319_1_817

private theorem ec11169_2319_1_914 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  ec11169_2319_1_179 ec11169_2319_1_817

private theorem ec11169_2319_1_917 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_104 d) :=
  ec11169_2319_1_185 ec11169_2319_1_816

private theorem ec11169_2319_1_918 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817 ec11169_2319_1_108 ec11169_2319_1_817 :=
  ec11169_2319_1_162 ec11169_2319_1_817

private theorem ec11169_2319_1_932 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847

private theorem ec11169_2319_1_937 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847

private theorem ec11169_2319_1_938 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 ec11169_2319_1_84 ec11169_2319_1_847 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847

private theorem ec11169_2319_1_1039 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_179 (ec11169_2319_1_929 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1042 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_190 (ec11169_2319_1_929 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1043 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_162 (ec11169_2319_1_929 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1055 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_935 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_935 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  fun (C : Nat) ↦ ec11169_2319_1_179 (ec11169_2319_1_935 C)

private theorem ec11169_2319_1_1062 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_935 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_935 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  fun (C : Nat) ↦ ec11169_2319_1_190 (ec11169_2319_1_935 C)

private theorem ec11169_2319_1_1065 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_935 C) ec11169_2319_1_108 (ec11169_2319_1_935 C) :=
  fun (C : Nat) ↦ ec11169_2319_1_162 (ec11169_2319_1_935 C)

private theorem ec11169_2319_1_1079 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_162 (ec11169_2319_1_949 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1083 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_179 (ec11169_2319_1_949 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1084 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_190 (ec11169_2319_1_949 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1231 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573 ec11169_2319_1_47 ec11169_2319_1_342 :=
  ec11169_2319_1_167 ec11169_2319_1_573 ec11169_2319_1_47 ec11169_2319_1_62 ec11169_2319_1_342 ec11169_2319_1_670

private theorem ec11169_2319_1_1232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574 ec11169_2319_1_47 ec11169_2319_1_267 :=
  ec11169_2319_1_167 ec11169_2319_1_574 ec11169_2319_1_47 ec11169_2319_1_64 ec11169_2319_1_267 ec11169_2319_1_657

private theorem ec11169_2319_1_1370 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_566 K ec_h0 ec_h1 Q) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_718 K ec_h0 ec_h1 Q ec11169_2319_1_254 (ec11169_2319_1_566 K ec_h0 ec_h1 Q) (ec11169_2319_1_716 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1385 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 ec11169_2319_1_61 ec11169_2319_1_385 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385 ec11169_2319_1_777

private theorem ec11169_2319_1_1395 :
    ∀ (C : Nat), @LE.le Real Real.instLE (ec11169_2319_1_596 C) (ec11169_2319_1_717 C) :=
  fun (C : Nat) ↦ ec11169_2319_1_721 C ec11169_2319_1_254 (ec11169_2319_1_596 C) (ec11169_2319_1_724 C)

private theorem ec11169_2319_1_1418 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_214) ec11169_2319_1_591 :=
  (ec11169_2319_1_617 ec11169_2319_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec11169_2319_1_591 ec11169_2319_1_254 ec11169_2319_1_355 ec11169_2319_1_598)).1

private theorem ec11169_2319_1_1419 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_597 K ec_h0 ec_h1 Q) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_754 K ec_h0 ec_h1 Q ec11169_2319_1_254 (ec11169_2319_1_597 K ec_h0 ec_h1 Q) (ec11169_2319_1_746 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 ec11169_2319_1_102 ec11169_2319_1_565 :=
  ec11169_2319_1_867 ec11169_2319_1_102 ec11169_2319_1_65 ec11169_2319_1_565 ec11169_2319_1_864

private theorem ec11169_2319_1_1466 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 ec11169_2319_1_102 ec11169_2319_1_570 :=
  ec11169_2319_1_863 ec11169_2319_1_102 ec11169_2319_1_66 ec11169_2319_1_570 ec11169_2319_1_865

private theorem ec11169_2319_1_1468 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 ec11169_2319_1_102 ec11169_2319_1_569 :=
  ec11169_2319_1_860 ec11169_2319_1_102 ec11169_2319_1_62 ec11169_2319_1_569 ec11169_2319_1_872

private theorem ec11169_2319_1_1500 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827 ec11169_2319_1_40 ec11169_2319_1_687 :=
  ec11169_2319_1_151 ec11169_2319_1_827 ec11169_2319_1_40 ec11169_2319_1_64 ec11169_2319_1_687 ec11169_2319_1_907

private theorem ec11169_2319_1_1501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817 ec11169_2319_1_43 ec11169_2319_1_402 :=
  ec11169_2319_1_173 ec11169_2319_1_817 ec11169_2319_1_43 ec11169_2319_1_591 ec11169_2319_1_402 ec11169_2319_1_918

private theorem ec11169_2319_1_1502 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816 ec11169_2319_1_40 ec11169_2319_1_272 :=
  ec11169_2319_1_151 ec11169_2319_1_816 ec11169_2319_1_40 ec11169_2319_1_615 ec11169_2319_1_272 ec11169_2319_1_908

private theorem ec11169_2319_1_1516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 ec11169_2319_1_56 ec11169_2319_1_424 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424 ec11169_2319_1_938

private theorem ec11169_2319_1_1607 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) ec11169_2319_1_43 ec11169_2319_1_402 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_173 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) ec11169_2319_1_43 (ec11169_2319_1_697 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1043 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1627 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_935 C) ec11169_2319_1_43 ec11169_2319_1_402 :=
  fun (C : Nat) ↦ ec11169_2319_1_173 (ec11169_2319_1_935 C) ec11169_2319_1_43 (ec11169_2319_1_717 C) ec11169_2319_1_402 (ec11169_2319_1_1065 C)

private theorem ec11169_2319_1_1639 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) ec11169_2319_1_43 ec11169_2319_1_402 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_173 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) ec11169_2319_1_43 (ec11169_2319_1_732 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1079 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1667 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 ec11169_2319_1_28 ec11169_2319_1_319 :=
  ec11169_2319_1_867 ec11169_2319_1_28 ec11169_2319_1_62 ec11169_2319_1_319 ec11169_2319_1_1465

private theorem ec11169_2319_1_1668 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 ec11169_2319_1_28 ec11169_2319_1_265 :=
  ec11169_2319_1_863 ec11169_2319_1_28 ec11169_2319_1_65 ec11169_2319_1_265 ec11169_2319_1_1466

private theorem ec11169_2319_1_1671 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_730 ec11169_2319_1_28 ec11169_2319_1_346 :=
  ec11169_2319_1_860 ec11169_2319_1_28 ec11169_2319_1_66 ec11169_2319_1_346 ec11169_2319_1_1468

private theorem ec11169_2319_1_1889 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 (Nat.add ec11169_2319_1_449 ec11169_2319_1_592) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_214 (nat_lit 0) (ec11169_2319_1_128 ec11169_2319_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_770) (ec11169_2319_1_759 ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385 ec11169_2319_1_777) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_770 ec11169_2319_1_449 ec11169_2319_1_592 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_770 ec11169_2319_1_316 Bool.true (nat_lit 99999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_770 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_770) (ec11169_2319_1_761 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004)) ec11169_2319_1_1385) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_770 ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_278 ec11169_2319_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_770 ec11169_2319_1_127 ec11169_2319_1_205 (nat_lit 100000) (ec11169_2319_1_759 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004)) ec11169_2319_1_1385)) (ec11169_2319_1_761 ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385 ec11169_2319_1_777) ec11169_2319_1_656))

private theorem ec11169_2319_1_1892 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2319_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec11169_2319_1_214 (ec11169_2319_1_79 sa) (ec11169_2319_1_356 sa) ec11169_2319_1_1889

private theorem ec11169_2319_1_1907 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 (ec11169_2319_1_206 ec11169_2319_1_817 ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_919) (ec11169_2319_1_913 ec11169_2319_1_43 ec11169_2319_1_591 ec11169_2319_1_402 ec11169_2319_1_918) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_919 ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_919 ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_919 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_919) (ec11169_2319_1_914 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec11169_2319_1_1501) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_919 ec11169_2319_1_255 ec11169_2319_1_591 ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_919 ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_913 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec11169_2319_1_1501)) (ec11169_2319_1_914 ec11169_2319_1_43 ec11169_2319_1_591 ec11169_2319_1_402 ec11169_2319_1_918) (ec11169_2319_1_617 ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec11169_2319_1_591 ec11169_2319_1_254 ec11169_2319_1_355 ec11169_2319_1_598)).1)))

private theorem ec11169_2319_1_1908 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 (Nat.add ec11169_2319_1_456 ec11169_2319_1_603) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 (nat_lit 0) (ec11169_2319_1_138 ec11169_2319_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_943) (ec11169_2319_1_937 ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424 ec11169_2319_1_938) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_943 ec11169_2319_1_456 ec11169_2319_1_603 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_943 ec11169_2319_1_336 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_943 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_943) (ec11169_2319_1_932 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec11169_2319_1_1516) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_943 ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_292 ec11169_2319_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_943 ec11169_2319_1_127 ec11169_2319_1_146 (nat_lit 69) (ec11169_2319_1_937 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec11169_2319_1_1516)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_943 ec11169_2319_1_615 ec11169_2319_1_343 (nat_lit 100) (ec11169_2319_1_932 ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424 ec11169_2319_1_938)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec11169_2319_1_1909 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2319_1_66 ec11169_2319_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec11169_2319_1_1913 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (ec11169_2319_1_206 (ec11169_2319_1_929 K ec_h0 ec_h1 Q) ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1044 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1042 K ec_h0 ec_h1 Q ec11169_2319_1_43 (ec11169_2319_1_697 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1043 K ec_h0 ec_h1 Q)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1044 K ec_h0 ec_h1 Q) ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1044 K ec_h0 ec_h1 Q) ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1044 K ec_h0 ec_h1 Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1044 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1039 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1607 K ec_h0 ec_h1 Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1044 K ec_h0 ec_h1 Q) ec11169_2319_1_255 (ec11169_2319_1_697 K ec_h0 ec_h1 Q) ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1044 K ec_h0 ec_h1 Q) ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_1042 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1607 K ec_h0 ec_h1 Q))) (ec11169_2319_1_1039 K ec_h0 ec_h1 Q ec11169_2319_1_43 (ec11169_2319_1_697 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1043 K ec_h0 ec_h1 Q)) (ec11169_2319_1_722 K ec_h0 ec_h1 Q ec11169_2319_1_127 (ec11169_2319_1_720 K ec_h0 ec_h1 Q ec11169_2319_1_254 (ec11169_2319_1_566 K ec_h0 ec_h1 Q) (ec11169_2319_1_716 K ec_h0 ec_h1 Q))).1)))

private theorem ec11169_2319_1_1914 :
    ∀ (C : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_717 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_717 C) (ec11169_2319_1_206 (ec11169_2319_1_935 C) ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_717 C) (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1057 C)) (ec11169_2319_1_1062 C ec11169_2319_1_43 (ec11169_2319_1_717 C) ec11169_2319_1_402 (ec11169_2319_1_1065 C)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1057 C) ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1057 C) ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1057 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1057 C)) (ec11169_2319_1_1055 C (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1627 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1057 C) ec11169_2319_1_255 (ec11169_2319_1_717 C) ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1057 C) ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_1062 C (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1627 C))) (ec11169_2319_1_1055 C ec11169_2319_1_43 (ec11169_2319_1_717 C) ec11169_2319_1_402 (ec11169_2319_1_1065 C)) (ec11169_2319_1_744 C ec11169_2319_1_127 (ec11169_2319_1_728 C ec11169_2319_1_254 (ec11169_2319_1_596 C) (ec11169_2319_1_724 C))).1)))

private theorem ec11169_2319_1_1916 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (ec11169_2319_1_206 (ec11169_2319_1_949 K ec_h0 ec_h1 Q) ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1076 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1084 K ec_h0 ec_h1 Q ec11169_2319_1_43 (ec11169_2319_1_732 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1079 K ec_h0 ec_h1 Q)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1076 K ec_h0 ec_h1 Q) ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1076 K ec_h0 ec_h1 Q) ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1076 K ec_h0 ec_h1 Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1076 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1083 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1639 K ec_h0 ec_h1 Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1076 K ec_h0 ec_h1 Q) ec11169_2319_1_255 (ec11169_2319_1_732 K ec_h0 ec_h1 Q) ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1076 K ec_h0 ec_h1 Q) ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_1084 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1639 K ec_h0 ec_h1 Q))) (ec11169_2319_1_1083 K ec_h0 ec_h1 Q ec11169_2319_1_43 (ec11169_2319_1_732 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1079 K ec_h0 ec_h1 Q)) (ec11169_2319_1_773 K ec_h0 ec_h1 Q ec11169_2319_1_127 (ec11169_2319_1_752 K ec_h0 ec_h1 Q ec11169_2319_1_254 (ec11169_2319_1_597 K ec_h0 ec_h1 Q) (ec11169_2319_1_746 K ec_h0 ec_h1 Q))).1)))

private theorem ec11169_2319_1_1929 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 :=
  ec11169_2319_1_129 (ec11169_2319_1_198 ec11169_2319_1_573 ec11169_2319_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_674) (ec11169_2319_1_680 ec11169_2319_1_47 ec11169_2319_1_62 ec11169_2319_1_342 ec11169_2319_1_670) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_674 ec11169_2319_1_454 ec11169_2319_1_580 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_674 ec11169_2319_1_260 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_674 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_674) (ec11169_2319_1_679 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1231) (ec11169_2319_1_208 ec11169_2319_1_816 (Nat.add ec11169_2319_1_510 ec11169_2319_1_611) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_912) (ec11169_2319_1_911 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1502) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_912 ec11169_2319_1_510 ec11169_2319_1_611 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_912 ec11169_2319_1_426 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_912 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 (nat_lit 0) ec11169_2319_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_912) (ec11169_2319_1_917 ec11169_2319_1_40 ec11169_2319_1_615 ec11169_2319_1_272 ec11169_2319_1_908) ec11169_2319_1_1908)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_912 ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_432 ec11169_2319_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_912 ec11169_2319_1_615 ec11169_2319_1_280 (nat_lit 594) (ec11169_2319_1_911 ec11169_2319_1_40 ec11169_2319_1_615 ec11169_2319_1_272 ec11169_2319_1_908)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_912 ec11169_2319_1_64 ec11169_2319_1_174 (nat_lit 256) (ec11169_2319_1_917 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1502)) ec11169_2319_1_457))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_674 ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_290 ec11169_2319_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_674 ec11169_2319_1_64 ec11169_2319_1_196 (nat_lit 5) (ec11169_2319_1_680 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1231)) (ec11169_2319_1_679 ec11169_2319_1_47 ec11169_2319_1_62 ec11169_2319_1_342 ec11169_2319_1_670) ec11169_2319_1_234)))

private theorem ec11169_2319_1_1934 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_812 B₀) (ec11169_2319_1_894 B₀)) (ec11169_2319_1_87 (ec11169_2319_1_869 K ec_h0 ec_h1 Q) (ec11169_2319_1_940 K ec_h0 ec_h1 Q))) (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_1114 sa C) (ec11169_2319_1_1184 sa C)) ec11169_2319_1_1223)) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ genericMarker.1.2.1.1

private theorem ec11169_2319_1_1943 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_835 C) (ec11169_2319_1_905 C)) ec11169_2319_1_1223) (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_826 K ec_h0 ec_h1 Q) (ec11169_2319_1_898 K ec_h0 ec_h1 Q)) (ec11169_2319_1_87 (ec11169_2319_1_850 K ec_h0 ec_h1 Q) (ec11169_2319_1_921 K ec_h0 ec_h1 Q)))) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ genericMarker.1.2.1.2

private theorem ec11169_2319_1_1950 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_1114 sa C) (ec11169_2319_1_1184 sa C)) ec11169_2319_1_1223) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ (ec11169_2319_1_1934 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2

private theorem ec11169_2319_1_1951 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_826 K ec_h0 ec_h1 Q) (ec11169_2319_1_898 K ec_h0 ec_h1 Q)) (ec11169_2319_1_87 (ec11169_2319_1_850 K ec_h0 ec_h1 Q) (ec11169_2319_1_921 K ec_h0 ec_h1 Q))) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ (ec11169_2319_1_1943 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2

private theorem ec11169_2319_1_1953 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_835 C) (ec11169_2319_1_905 C)) ec11169_2319_1_1223) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ (ec11169_2319_1_1943 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).1

private theorem ec11169_2319_1_1955 :
    ∀ (i : Nat), ec11169_2319_1_700 i → ec11169_2319_1_700 i :=
  fun (i : Nat) ↦ @ec11169_2319_1_88 ec11169_2319_1_700 ec11169_2319_1_800 i

private theorem ec11169_2319_1_1958 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec11169_2319_1_37 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (i : Nat) ↦ ec11169_2319_1_610 (nat_lit 2) (ec11169_2319_1_37 i)

private theorem ec11169_2319_1_1960 :
    ∀ (i : Nat), ec11169_2319_1_621 (ec11169_2319_1_37 i) → ec11169_2319_1_621 (ec11169_2319_1_37 i) :=
  fun (i : Nat) ↦ @id (ec11169_2319_1_621 (ec11169_2319_1_37 i))

private theorem ec11169_2319_1_1963 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec11169_2319_1_697 K ec_h0 ec_h1 Q) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_729 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1965 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_697 K ec_h0 ec_h1 Q)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_697 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_722 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1966 :
    ∀ (m n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1931 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LE.le Real Real.instLE (ec11169_2319_1_1931 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec11169_2319_1_1931 m)

private theorem ec11169_2319_1_1971 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) n x → @LT.lt Real Real.instLT (ec11169_2319_1_732 K ec_h0 ec_h1 Q) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_758 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1975 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1916 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1980 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) n x → @LT.lt Real Real.instLT (ec11169_2319_1_697 K ec_h0 ec_h1 Q) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_735 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1981 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_597 K ec_h0 ec_h1 Q) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1419 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1984 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_732 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec11169_2319_1_732 K ec_h0 ec_h1 Q) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_779 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1985 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_732 K ec_h0 ec_h1 Q) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_732 K ec_h0 ec_h1 Q)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_732 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_773 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1988 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1913 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1993 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_110 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1994 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_566 K ec_h0 ec_h1 Q) (ec11169_2319_1_697 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1370 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1995 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_731 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1997 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_775 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1998 :
    ∀ (i : Nat), @LT.lt Real Real.instLT ec11169_2319_1_591 (ec11169_2319_1_1957 i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_618 (ec11169_2319_1_1957 i) ec11169_2319_1_1907

private theorem ec11169_2319_1_2000 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec11169_2319_1_1957 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (i : Nat) ↦ ec11169_2319_1_610 (nat_lit 1) (ec11169_2319_1_1957 i)

private theorem ec11169_2319_1_2003 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 2) (ec11169_2319_1_1957 i) → @LT.lt Real Real.instLT ec11169_2319_1_591 (ec11169_2319_1_1957 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_616 (nat_lit 2) (ec11169_2319_1_1957 i)

private theorem ec11169_2319_1_2006 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_37 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 m))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec11169_2319_1_37 m) C).2.2.1

private theorem ec11169_2319_1_2008 :
    ∀ (m : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) y) b → @Eq Real x y → @Eq Real a b :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2011 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec11169_2319_1_2004 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2015 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (ec11169_2319_1_2001 C m) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec11169_2319_1_2001 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec11169_2319_1_2001 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec11169_2319_1_2001 C m)

private theorem ec11169_2319_1_2016 :
    ∀ (m : Nat), @Eq Real (ec11169_2319_1_2004 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2019 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec11169_2319_1_2001 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec11169_2319_1_2001 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2015 C m).2

private theorem ec11169_2319_1_2020 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_37 i) (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec11169_2319_1_37 i) (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)).2.2.1

private theorem ec11169_2319_1_2021 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2001 C m) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2015 C m).1

private theorem ec11169_2319_1_2022 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec11169_2319_1_501 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1931 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec11169_2319_1_501 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LE.le Real Real.instLE (ec11169_2319_1_1931 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec11169_2319_1_501 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_1966 m (ec11169_2319_1_501 C)).2

private theorem ec11169_2319_1_2024 :
    ∀ (C m : Nat), (@LE.le Real Real.instLE (ec11169_2319_1_2001 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2001 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2319_1_2001 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2319_1_2025 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 1) (ec11169_2319_1_2005 i) → @LT.lt Real Real.instLT ec11169_2319_1_591 (ec11169_2319_1_2005 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_616 (nat_lit 1) (ec11169_2319_1_2005 i)

private theorem ec11169_2319_1_2029 :
    ∀ (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i)

private theorem ec11169_2319_1_2034 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2035 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec11169_2319_1_2005 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2005 i)) :=
  fun (i : Nat) ↦ ec11169_2319_1_610 (nat_lit 0) (ec11169_2319_1_2005 i)

private theorem ec11169_2319_1_2038 :
    ∀ (i : Nat), @LT.lt Real Real.instLT ec11169_2319_1_591 (ec11169_2319_1_2005 i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_618 (ec11169_2319_1_2005 i) ec11169_2319_1_1907

private theorem ec11169_2319_1_2039 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2022 C m).1

private theorem ec11169_2319_1_2042 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_79 sa) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_79 sa) → @LT.lt Real Real.instLT (ec11169_2319_1_1957 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_79 sa) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_79 sa) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec11169_2319_1_1957 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_79 sa) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_79 sa) → @LE.le Real Real.instLE (ec11169_2319_1_1957 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_79 sa) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_79 sa) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_1957 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_79 sa) → @LE.le Real Real.instLE (ec11169_2319_1_79 sa) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LE.le Real Real.instLE (ec11169_2319_1_1957 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)))))))))))))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)

private theorem ec11169_2319_1_2043 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec11169_2319_1_501 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1931 m))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2022 C m).2.1

private theorem ec11169_2319_1_2044 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec11169_2319_1_2010 C m)) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec11169_2319_1_2010 C m)).1

private theorem ec11169_2319_1_2046 :
    ∀ (i : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2005 i) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2005 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2005 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_2005 i)).2.1

private theorem ec11169_2319_1_2051 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2028 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec11169_2319_1_2028 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec11169_2319_1_2028 m)

private theorem ec11169_2319_1_2052 :
    ∀ (m : Nat), @Eq Real (ec11169_2319_1_2026 m) (ec11169_2319_1_2026 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec11169_2319_1_2026 m)

private theorem ec11169_2319_1_2059 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec11169_2319_1_2033 C m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec11169_2319_1_2033 C m))) (ec11169_2319_1_2033 C m)) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec11169_2319_1_2033 C m)

private theorem ec11169_2319_1_2060 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec11169_2319_1_2028 m)) (ec11169_2319_1_2028 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec11169_2319_1_2028 m)

private theorem ec11169_2319_1_2064 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec11169_2319_1_2033 C m))) (ec11169_2319_1_2033 C m) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2059 C m).2

private theorem ec11169_2319_1_2065 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec11169_2319_1_2033 C m)) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2059 C m).1

private theorem ec11169_2319_1_2066 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LT.lt Real Real.instLT (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2004 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2004 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)

private theorem ec11169_2319_1_2067 :
    ∀ (C m : Nat) (a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) ec11169_2319_1_216) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2319_1_67 C) ec11169_2319_1_216)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C) ec11169_2319_1_216

private theorem ec11169_2319_1_2076 :
    ∀ (C m : Nat), (@LE.le Real Real.instLE (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2319_1_2077 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 0) (ec11169_2319_1_2040 i) → @LT.lt Real Real.instLT ec11169_2319_1_591 (ec11169_2319_1_2040 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_616 (nat_lit 0) (ec11169_2319_1_2040 i)

private theorem ec11169_2319_1_2078 :
    ∀ (C m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec11169_2319_1_2033 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2033 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec11169_2319_1_2033 C m))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_2033 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec11169_2319_1_2033 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2033 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec11169_2319_1_2033 C m))) (@LE.le Real Real.instLE (ec11169_2319_1_2033 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec11169_2319_1_2033 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec11169_2319_1_2033 C m)

private theorem ec11169_2319_1_2084 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1959 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1959 m) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m))))))))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)).2.2.2.2.2

private theorem ec11169_2319_1_2086 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1959 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1959 m) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)))))))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2084 C m).2

private theorem ec11169_2319_1_2091 :
    ∀ (C m : Nat) (y : Real), @LT.lt Real Real.instLT (ec11169_2319_1_2053 C m) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2053 C m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2053 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2319_1_2053 C m)

private theorem ec11169_2319_1_2109 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2066 C m).2.2.2.2.1

private theorem ec11169_2319_1_2112 :
    ∀ (C m : Nat) (y : Real), @LT.lt Real Real.instLT (ec11169_2319_1_2090 C m) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2090 C m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2090 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2319_1_2090 C m)

private theorem ec11169_2319_1_2114 :
    ∀ (C m : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2090 C m) → @LT.lt Real Real.instLT (ec11169_2319_1_2090 C m) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2090 C m)

private theorem ec11169_2319_1_2118 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2009 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2009 sa i) (ec11169_2319_1_1959 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1959 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2009 sa i) (ec11169_2319_1_1959 m)

private theorem ec11169_2319_1_2123 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ (ec11169_2319_1_2042 sa i).2.2.2.2.2.2.2.2.2.2.1

private theorem ec11169_2319_1_2140 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2017 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2009 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i)

private theorem ec11169_2319_1_2142 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1978 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_37 m) (ec11169_2319_1_1978 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq m (ec11169_2319_1_1961 sa i) a)

private theorem ec11169_2319_1_2145 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2007 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2017 sa i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2017 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2017 sa i)

private theorem ec11169_2319_1_2148 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2001 C m) → @LE.le Real Real.instLE (ec11169_2319_1_2001 C m) (ec11169_2319_1_2033 C m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2001 C m) (ec11169_2319_1_2033 C m)

private theorem ec11169_2319_1_2152 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1958 i (ec11169_2319_1_1960 i (ec11169_2319_1_1955 i (ec11169_2319_1_1953 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2))

private theorem ec11169_2319_1_2154 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1978 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1982 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_1978 sa i) (ec11169_2319_1_1982 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))

private theorem ec11169_2319_1_2155 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1958 i (ec11169_2319_1_1960 i (ec11169_2319_1_1955 i (ec11169_2319_1_1950 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2))

private theorem ec11169_2319_1_2157 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ (ec11169_2319_1_2042 sa i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_214 (ec11169_2319_1_79 sa) ec11169_2319_1_1889 (ec11169_2319_1_356 sa))

private theorem ec11169_2319_1_2163 :
    ∀ (C m : Nat) (z : Real), @Eq Real (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) z → @Eq Real (ec11169_2319_1_2014 C m) z → @Eq Real (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m)

private theorem ec11169_2319_1_2166 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2062 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2168 :
    ∀ (C m : Nat) (b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_469 C)) b → @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_469 C) → @Eq Real (ec11169_2319_1_2014 C m) b :=
  fun (C m : Nat) ↦ ec11169_2319_1_2008 m (ec11169_2319_1_545 C) (ec11169_2319_1_469 C) (ec11169_2319_1_2014 C m)

private theorem ec11169_2319_1_2178 :
    ∀ (C m : Nat) (c : Real), @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_743 C) → @Eq Real (ec11169_2319_1_2004 m) (ec11169_2319_1_2028 m) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_743 C) (ec11169_2319_1_2028 m)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_2004 m)) c :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2319_1_545 C) (ec11169_2319_1_2004 m) (ec11169_2319_1_743 C) (ec11169_2319_1_2028 m)

private theorem ec11169_2319_1_2179 :
    ∀ (C m : Nat) (c : Real), @Eq Real (ec11169_2319_1_2004 m) (ec11169_2319_1_2028 m) → @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_743 C) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2028 m) (ec11169_2319_1_743 C)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_545 C)) c :=
  fun (C m : Nat) ↦ ec11169_2319_1_2011 m (ec11169_2319_1_545 C) (ec11169_2319_1_2028 m) (ec11169_2319_1_743 C)

private theorem ec11169_2319_1_2181 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2033 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_2033 C m)).2.1 (ec11169_2319_1_2044 C m)

private theorem ec11169_2319_1_2182 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_755 C (nat_lit 2) (ec11169_2319_1_37 i) (@id (ec11169_2319_1_782 C (ec11169_2319_1_37 i)) (@ec11169_2319_1_88 (ec11169_2319_1_835 C) (ec11169_2319_1_905 C) i (ec11169_2319_1_1953 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).1))

private theorem ec11169_2319_1_2189 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2062 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i)

private theorem ec11169_2319_1_2196 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) → @LE.le Real Real.instLE (ec11169_2319_1_2033 C m) (ec11169_2319_1_2090 C m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2090 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) (ec11169_2319_1_2090 C m)

private theorem ec11169_2319_1_2201 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2000 i (ec11169_2319_1_2152 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2208 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2000 i (ec11169_2319_1_2155 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2210 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2017 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2020 sa i)

private theorem ec11169_2319_1_2211 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_323 (ec11169_2319_1_2207 sa i)

private theorem ec11169_2319_1_2212 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_282 (ec11169_2319_1_2207 sa i)

private theorem ec11169_2319_1_2213 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_258 (ec11169_2319_1_2207 sa i)

private theorem ec11169_2319_1_2214 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_258 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2215 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_282 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2219 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_274 (ec11169_2319_1_2207 sa i)

private theorem ec11169_2319_1_2220 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_274 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2221 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_323 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2222 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2001 C m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2001 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m)) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_2319_1_2001 C m) (ec11169_2319_1_2033 C m) (ec11169_2319_1_2021 C m)

private theorem ec11169_2319_1_2227 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2216 sa i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2216 sa i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2216 sa i) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2216 sa i)

private theorem ec11169_2319_1_2230 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2218 sa i)

private theorem ec11169_2319_1_2231 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2218 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2218 sa i)

private theorem ec11169_2319_1_2233 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2216 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2216 sa i)

private theorem ec11169_2319_1_2246 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_2001 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_2001 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2019 C m).2

private theorem ec11169_2319_1_2250 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_755 C (nat_lit 1) (ec11169_2319_1_1957 i) (ec11169_2319_1_2182 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2254 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @LE.le Real Real.instLE (ec11169_2319_1_2009 sa i) (ec11169_2319_1_1959 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_1959 m) (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2142 sa i m a)

private theorem ec11169_2319_1_2255 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_829 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_520 ec11169_2319_1_829) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2230 sa i ec11169_2319_1_520 ec11169_2319_1_829 Bool.false Bool.false

private theorem ec11169_2319_1_2259 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_470 ec11169_2319_1_1047) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2230 sa i ec11169_2319_1_470 ec11169_2319_1_1047 Bool.true Bool.false

private theorem ec11169_2319_1_2278 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2009 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_1959 m) (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2142 sa i m a)

private theorem ec11169_2319_1_2280 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2033 C m) (ec11169_2319_1_2090 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2090 C m) (ec11169_2319_1_2033 C m) (ec11169_2319_1_2064 C m)

private theorem ec11169_2319_1_2283 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2090 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m)) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2090 C m) (ec11169_2319_1_2033 C m) (ec11169_2319_1_2064 C m)

private theorem ec11169_2319_1_2285 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2154 sa i)

private theorem ec11169_2319_1_2301 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1995 K ec_h0 ec_h1 Q (nat_lit 2) (ec11169_2319_1_37 i) (@id (ec11169_2319_1_748 K ec_h0 ec_h1 Q (ec11169_2319_1_37 i)) (@ec11169_2319_1_88 (ec11169_2319_1_826 K ec_h0 ec_h1 Q) (ec11169_2319_1_898 K ec_h0 ec_h1 Q) i (ec11169_2319_1_1951 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).1))

private theorem ec11169_2319_1_2305 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1997 K ec_h0 ec_h1 Q (nat_lit 2) (ec11169_2319_1_37 i) (@id (ec11169_2319_1_788 K ec_h0 ec_h1 Q (ec11169_2319_1_37 i)) (@ec11169_2319_1_88 (ec11169_2319_1_850 K ec_h0 ec_h1 Q) (ec11169_2319_1_921 K ec_h0 ec_h1 Q) i (ec11169_2319_1_1951 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2))

private theorem ec11169_2319_1_2329 :
    ∀ (C m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_469 C)) (ec11169_2319_1_2171 C m) → @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_469 C) → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2168 C m (ec11169_2319_1_2171 C m)

private theorem ec11169_2319_1_2344 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1997 K ec_h0 ec_h1 Q (nat_lit 1) (ec11169_2319_1_1957 i) (ec11169_2319_1_2305 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2347 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1995 K ec_h0 ec_h1 Q (nat_lit 1) (ec11169_2319_1_1957 i) (ec11169_2319_1_2301 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2351 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2157 sa i (ec11169_2319_1_1998 i (ec11169_2319_1_2003 i (ec11169_2319_1_2152 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2352 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec11169_2319_1_2121 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec11169_2319_1_2085 C m))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec11169_2319_1_2121 C m) (ec11169_2319_1_2085 C m) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec11169_2319_1_127 (ec11169_2319_1_2085 C m) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec11169_2319_1_2354 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @LE.le Real Real.instLE (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2004 m) (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2278 sa i m a)

private theorem ec11169_2319_1_2357 :
    ∀ (C m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2319_1_67 C) ec11169_2319_1_216)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2067 C m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec11169_2319_1_2045 C m)) (ec11169_2319_1_2052 m)

private theorem ec11169_2319_1_2358 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_2038 i (ec11169_2319_1_2025 i (ec11169_2319_1_2208 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2372 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_749 C (ec11169_2319_1_2005 i) (ec11169_2319_1_1914 C) (ec11169_2319_1_753 C (nat_lit 1) (ec11169_2319_1_2005 i) (ec11169_2319_1_2250 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2376 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2157 sa i (ec11169_2319_1_1998 i (ec11169_2319_1_2003 i (ec11169_2319_1_2155 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))

private theorem ec11169_2319_1_2378 :
    ∀ (C m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2090 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) (ec11169_2319_1_2090 C m) (ec11169_2319_1_2044 C m) (ec11169_2319_1_2280 C m)

private theorem ec11169_2319_1_2387 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2157 sa i (ec11169_2319_1_749 C (ec11169_2319_1_1957 i) (ec11169_2319_1_1914 C) (ec11169_2319_1_753 C (nat_lit 2) (ec11169_2319_1_1957 i) (ec11169_2319_1_2182 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))

private theorem ec11169_2319_1_2398 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) ec11169_2319_1_100 (ec11169_2319_1_2177 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2211 sa i ec11169_2319_1_100 (ec11169_2319_1_150 sa) (ec11169_2319_1_2177 sa i) (ec11169_2319_1_2213 sa i)

private theorem ec11169_2319_1_2401 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) ec11169_2319_1_100 (ec11169_2319_1_2133 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2221 sa i ec11169_2319_1_100 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i) (ec11169_2319_1_2214 sa i)

private theorem ec11169_2319_1_2407 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2157 sa i (ec11169_2319_1_1963 K ec_h0 ec_h1 Q (ec11169_2319_1_1957 i) (ec11169_2319_1_1988 K ec_h0 ec_h1 Q) (ec11169_2319_1_1980 K ec_h0 ec_h1 Q (nat_lit 2) (ec11169_2319_1_1957 i) (ec11169_2319_1_2301 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2421 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_1984 K ec_h0 ec_h1 Q (ec11169_2319_1_2005 i) (ec11169_2319_1_1975 K ec_h0 ec_h1 Q) (ec11169_2319_1_1971 K ec_h0 ec_h1 Q (nat_lit 1) (ec11169_2319_1_2005 i) (ec11169_2319_1_2344 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2425 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_1963 K ec_h0 ec_h1 Q (ec11169_2319_1_2005 i) (ec11169_2319_1_1988 K ec_h0 ec_h1 Q) (ec11169_2319_1_1980 K ec_h0 ec_h1 Q (nat_lit 1) (ec11169_2319_1_2005 i) (ec11169_2319_1_2347 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2450 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2407 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2451 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2157 sa i (ec11169_2319_1_1984 K ec_h0 ec_h1 Q (ec11169_2319_1_1957 i) (ec11169_2319_1_1975 K ec_h0 ec_h1 Q) (ec11169_2319_1_1971 K ec_h0 ec_h1 Q (nat_lit 2) (ec11169_2319_1_1957 i) (ec11169_2319_1_2305 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))

private theorem ec11169_2319_1_2461 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2009 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2007 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2007 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2007 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2154 sa i))) (ec11169_2319_1_2020 sa i))

private theorem ec11169_2319_1_2485 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) ec11169_2319_1_16 (ec11169_2319_1_2092 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2221 sa i ec11169_2319_1_16 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2401 sa i)

private theorem ec11169_2319_1_2490 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) ec11169_2319_1_16 (ec11169_2319_1_2092 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2211 sa i ec11169_2319_1_16 (ec11169_2319_1_2005 i) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2398 sa i)

private theorem ec11169_2319_1_2491 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2461 sa i)

private theorem ec11169_2319_1_2518 :
    ∀ (m : Nat), @Eq Real (ec11169_2319_1_2026 m) (ec11169_2319_1_2037 m) :=
  fun (m : Nat) ↦ ec11169_2319_1_2008 m ec11169_2319_1_216 ec11169_2319_1_237 (ec11169_2319_1_2026 m) (ec11169_2319_1_2037 m) (ec11169_2319_1_2052 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec11169_2319_1_2004 m) (nat_lit 5) ec11169_2319_1_127 (ec11169_2319_1_2004 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2319_1_2028 m) (ec11169_2319_1_2004 m) (ec11169_2319_1_2028 m) (ec11169_2319_1_2011 m ec11169_2319_1_127 (ec11169_2319_1_2028 m) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2016 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec11169_2319_1_127) (ec11169_2319_1_2051 m)) (ec11169_2319_1_2016 m))) ec11169_2319_1_653

private theorem ec11169_2319_1_2524 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add (nat_lit 0) ec11169_2319_1_489) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2218 sa i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) (nat_lit 0) ec11169_2319_1_489 (ec11169_2319_1_2231 sa i) (ec11169_2319_1_2215 sa i ec11169_2319_1_100 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i) (ec11169_2319_1_2214 sa i))

private theorem ec11169_2319_1_2588 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_928 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)

private theorem ec11169_2319_1_2589 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_150 sa) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add (nat_lit 0) ec11169_2319_1_416) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2218 sa i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_150 sa) (nat_lit 0) ec11169_2319_1_416 (ec11169_2319_1_2231 sa i) (ec11169_2319_1_2215 sa i ec11169_2319_1_16 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2401 sa i))

private theorem ec11169_2319_1_2590 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_928 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)

private theorem ec11169_2319_1_2592 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)

private theorem ec11169_2319_1_2594 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)

private theorem ec11169_2319_1_2595 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2596 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2597 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2598 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2599 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2600 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2601 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2602 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2591 sa C i m)

private theorem ec11169_2319_1_2604 :
    ∀ (C m : Nat), @Eq Real (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2163 C m (ec11169_2319_1_2082 C m) (ec11169_2319_1_2179 C m (ec11169_2319_1_2082 C m) (ec11169_2319_1_2016 m) (ec11169_2319_1_555 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec11169_2319_1_545 C) (ec11169_2319_1_2028 m) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2051 m))) (ec11169_2319_1_2178 C m (ec11169_2319_1_2082 C m) (ec11169_2319_1_555 C) (ec11169_2319_1_2016 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec11169_2319_1_545 C) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2028 m) (ec11169_2319_1_2060 m)))

private theorem ec11169_2319_1_2605 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_959) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2598 sa C i m ec11169_2319_1_127 ec11169_2319_1_959

private theorem ec11169_2319_1_2608 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_922 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)

private theorem ec11169_2319_1_2609 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_922 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)

private theorem ec11169_2319_1_2610 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)

private theorem ec11169_2319_1_2612 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)

private theorem ec11169_2319_1_2613 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2614 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2615 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2616 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2617 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2618 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2619 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2620 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2621 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2611 sa C i m)

private theorem ec11169_2319_1_2623 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_957 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_957) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2616 sa C i m ec11169_2319_1_127 ec11169_2319_1_957

private theorem ec11169_2319_1_2628 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2629 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_951 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2630 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2631 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_951 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2632 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2633 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2634 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2635 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2636 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2637 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2638 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2639 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2640 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2641 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2642 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_995 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_995) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_127 ec11169_2319_1_995

private theorem ec11169_2319_1_2643 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2039 C m (ec11169_2319_1_2118 sa i m (ec11169_2319_1_2140 sa i (ec11169_2319_1_2145 sa i (ec11169_2319_1_2351 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (ec11169_2319_1_2210 sa i)) (ec11169_2319_1_2285 sa i)) (ec11169_2319_1_2254 sa i m a))

private theorem ec11169_2319_1_2648 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_985 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2651 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_985 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2652 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2653 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2654 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2655 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2656 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2657 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2658 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2659 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2660 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2661 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2662 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2663 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2664 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_1013 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_1013) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_127 ec11169_2319_1_1013

private theorem ec11169_2319_1_2666 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_1034 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)

private theorem ec11169_2319_1_2667 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_1034 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)

private theorem ec11169_2319_1_2668 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)

private theorem ec11169_2319_1_2670 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)

private theorem ec11169_2319_1_2671 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2672 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2673 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2674 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2675 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2676 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2677 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2678 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2679 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2680 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2681 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2669 sa C i m)

private theorem ec11169_2319_1_2682 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) y l → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2673 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2319_1_2683 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_1094 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_1094) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2676 sa C i m ec11169_2319_1_127 ec11169_2319_1_1094

private theorem ec11169_2319_1_2685 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i)) (ec11169_2319_1_507 ec11169_2319_1_1047) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_325 (ec11169_2319_1_2204 sa i) (ec11169_2319_1_507 ec11169_2319_1_1047) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) (nat_lit 0) ec11169_2319_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_2218 sa i)) (ec11169_2319_1_2220 sa i (nat_lit 1) (ec11169_2319_1_2056 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_2485 sa i)) (nat_lit 0) ((by decide +kernel))

private theorem ec11169_2319_1_2688 :
    ∀ (C m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2329 C m (ec11169_2319_1_2604 C m) (ec11169_2319_1_2357 C m) (ec11169_2319_1_171 C)

private theorem ec11169_2319_1_2689 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_470 ec11169_2319_1_1047) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2259 sa i (ec11169_2319_1_2589 sa i (ec11169_2319_1_578 sa (ec11169_2319_1_540 (ec11169_2319_1_320 ec11169_2319_1_742 (Nat.add ec11169_2319_1_506 ec11169_2319_1_1052) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 (nat_lit 0) ec11169_2319_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_871) (ec11169_2319_1_857 ec11169_2319_1_102 ec11169_2319_1_65 ec11169_2319_1_565 ec11169_2319_1_864) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_884 ec11169_2319_1_506 ec11169_2319_1_1052 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_871 ec11169_2319_1_391 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_871 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 (nat_lit 0) ec11169_2319_1_262 ec11169_2319_1_888 (ec11169_2319_1_861 (nat_lit 1) ec11169_2319_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1667) ec11169_2319_1_1909)) (ec11169_2319_1_884 ec11169_2319_1_490 ec11169_2319_1_846 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_871 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_388 ec11169_2319_1_888 (ec11169_2319_1_861 ec11169_2319_1_28 ec11169_2319_1_62 ec11169_2319_1_319 ec11169_2319_1_1465) ec11169_2319_1_1929) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_871 ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_643 ec11169_2319_1_496 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec11169_2319_1_871 ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_390 ec11169_2319_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_871 ec11169_2319_1_66 ec11169_2319_1_313 (nat_lit 5) (ec11169_2319_1_857 (nat_lit 1) ec11169_2319_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1667)) (ec11169_2319_1_857 ec11169_2319_1_28 ec11169_2319_1_62 ec11169_2319_1_319 ec11169_2319_1_1465)) (ec11169_2319_1_861 ec11169_2319_1_102 ec11169_2319_1_65 ec11169_2319_1_565 ec11169_2319_1_864) ec11169_2319_1_450)))) ec11169_2319_1_814) (ec11169_2319_1_1892 sa)))

private theorem ec11169_2319_1_2692 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2061 sa i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_664 ec11169_2319_1_296) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2218 sa i) (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_664 ec11169_2319_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2218 sa i) (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_408 ec11169_2319_1_477 (ec11169_2319_1_2220 sa i ec11169_2319_1_16 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2401 sa i)) (ec11169_2319_1_2220 sa i ec11169_2319_1_100 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i) (ec11169_2319_1_2214 sa i))) (ec11169_2319_1_2215 sa i (nat_lit 1) (ec11169_2319_1_2056 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_2485 sa i))

private theorem ec11169_2319_1_2693 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_470 ec11169_2319_1_1047) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2259 sa i (ec11169_2319_1_2589 sa i (ec11169_2319_1_578 sa (ec11169_2319_1_540 (ec11169_2319_1_320 ec11169_2319_1_737 (Nat.add ec11169_2319_1_567 ec11169_2319_1_1006) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 (nat_lit 0) ec11169_2319_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_862) (ec11169_2319_1_868 ec11169_2319_1_28 ec11169_2319_1_65 ec11169_2319_1_265 ec11169_2319_1_1466) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_883 ec11169_2319_1_567 ec11169_2319_1_1006 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_862 ec11169_2319_1_529 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_862 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 (nat_lit 0) ec11169_2319_1_496 ec11169_2319_1_873 (ec11169_2319_1_870 ec11169_2319_1_102 ec11169_2319_1_66 ec11169_2319_1_570 ec11169_2319_1_865) ec11169_2319_1_1909)) (ec11169_2319_1_883 ec11169_2319_1_391 ec11169_2319_1_845 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_862 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_262 ec11169_2319_1_873 (ec11169_2319_1_870 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1668) (ec11169_2319_1_129 (ec11169_2319_1_198 ec11169_2319_1_574 (Nat.add ec11169_2319_1_505 ec11169_2319_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_678) (ec11169_2319_1_668 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1232) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_678 ec11169_2319_1_505 ec11169_2319_1_587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_678 ec11169_2319_1_362 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_678 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_678) (ec11169_2319_1_683 ec11169_2319_1_47 ec11169_2319_1_64 ec11169_2319_1_267 ec11169_2319_1_657) (ec11169_2319_1_208 ec11169_2319_1_827 (Nat.add ec11169_2319_1_448 ec11169_2319_1_614) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_916) (ec11169_2319_1_906 ec11169_2319_1_40 ec11169_2319_1_64 ec11169_2319_1_687 ec11169_2319_1_907) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_916 ec11169_2319_1_448 ec11169_2319_1_614 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_916 ec11169_2319_1_337 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_916 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 (nat_lit 0) ec11169_2319_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_916) (ec11169_2319_1_909 (nat_lit 1) ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1500) ec11169_2319_1_1908)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_916 ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_261 ec11169_2319_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_916 ec11169_2319_1_615 ec11169_2319_1_199 (nat_lit 594) (ec11169_2319_1_906 (nat_lit 1) ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1500)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_916 ec11169_2319_1_64 ec11169_2319_1_293 (nat_lit 256) (ec11169_2319_1_909 ec11169_2319_1_40 ec11169_2319_1_64 ec11169_2319_1_687 ec11169_2319_1_907)) ec11169_2319_1_457))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_678 ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_433 ec11169_2319_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_678 ec11169_2319_1_64 ec11169_2319_1_269 (nat_lit 5) (ec11169_2319_1_668 ec11169_2319_1_47 ec11169_2319_1_64 ec11169_2319_1_267 ec11169_2319_1_657)) (ec11169_2319_1_683 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1232) ec11169_2319_1_234))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_862 ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_682 ec11169_2319_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec11169_2319_1_862 ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_525 ec11169_2319_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_862 ec11169_2319_1_66 ec11169_2319_1_472 (nat_lit 5) (ec11169_2319_1_868 ec11169_2319_1_102 ec11169_2319_1_66 ec11169_2319_1_570 ec11169_2319_1_865)) (ec11169_2319_1_868 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1668)) (ec11169_2319_1_870 ec11169_2319_1_28 ec11169_2319_1_65 ec11169_2319_1_265 ec11169_2319_1_1466) ec11169_2319_1_450)))) ec11169_2319_1_814) (ec11169_2319_1_1892 sa)))

private theorem ec11169_2319_1_2696 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_896 (ec11169_2319_1_2548 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_896 (ec11169_2319_1_2004 m) (ec11169_2319_1_2548 sa C i m) (ec11169_2319_1_2592 sa C i m)

private theorem ec11169_2319_1_2697 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) (ec11169_2319_1_2004 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_922 ec11169_2319_1_895) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2608 sa C i m ec11169_2319_1_895 (ec11169_2319_1_2004 m) (ec11169_2319_1_2585 sa C i m) (ec11169_2319_1_2612 sa C i m)

private theorem ec11169_2319_1_2698 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_895 (ec11169_2319_1_2585 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_895 (ec11169_2319_1_2004 m) (ec11169_2319_1_2585 sa C i m) (ec11169_2319_1_2612 sa C i m)

private theorem ec11169_2319_1_2699 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_927 (ec11169_2319_1_2593 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_927 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2593 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2628 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2702 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_947 (ec11169_2319_1_2645 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_947 (ec11169_2319_1_2004 m) (ec11169_2319_1_2645 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2652 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2704 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_988 (ec11169_2319_1_2647 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_988 (ec11169_2319_1_150 sa) (ec11169_2319_1_2647 sa C i m) (ec11169_2319_1_2668 sa C i m)

private theorem ec11169_2319_1_2709 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_880 (ec11169_2319_1_2539 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_880 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2539 sa C i m) (ec11169_2319_1_2696 sa C i m)

private theorem ec11169_2319_1_2711 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_882 (ec11169_2319_1_2544 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_882 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2544 sa C i m) (ec11169_2319_1_2698 sa C i m)

private theorem ec11169_2319_1_2712 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_899 (ec11169_2319_1_2565 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_899 (ec11169_2319_1_2004 m) (ec11169_2319_1_2565 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2699 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2715 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_924 (ec11169_2319_1_2626 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_924 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2626 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2702 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2716 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_945 (ec11169_2319_1_2644 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_945 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2644 sa C i m) (ec11169_2319_1_2704 sa C i m)

private theorem ec11169_2319_1_2720 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_853 (ec11169_2319_1_2526 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_853 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2526 sa C i m) (ec11169_2319_1_2709 sa C i m)

private theorem ec11169_2319_1_2721 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_843 (ec11169_2319_1_2535 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_843 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2535 sa C i m) (ec11169_2319_1_2711 sa C i m)

private theorem ec11169_2319_1_2722 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_891 (ec11169_2319_1_2543 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_891 (ec11169_2319_1_150 sa) (ec11169_2319_1_2543 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2712 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2726 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_904 (ec11169_2319_1_2603 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_904 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2603 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2715 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2729 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_831 (ec11169_2319_1_2497 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_831 (ec11169_2319_1_2013 C m) (ec11169_2319_1_2497 sa C i m) (ec11169_2319_1_2720 sa C i m)

private theorem ec11169_2319_1_2730 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_926 (ec11169_2319_1_2624 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_926 (ec11169_2319_1_2004 m) (ec11169_2319_1_2624 sa C i m) (ec11169_2319_1_2716 sa C i m)

private theorem ec11169_2319_1_2731 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) (ec11169_2319_1_2004 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_1034 ec11169_2319_1_926) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2667 sa C i m ec11169_2319_1_926 (ec11169_2319_1_2004 m) (ec11169_2319_1_2624 sa C i m) (ec11169_2319_1_2716 sa C i m)

private theorem ec11169_2319_1_2733 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_818 (ec11169_2319_1_2529 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_818 (ec11169_2319_1_150 sa) (ec11169_2319_1_2529 sa C i m) (ec11169_2319_1_2721 sa C i m)

private theorem ec11169_2319_1_2734 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_851 (ec11169_2319_1_2533 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_851 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2533 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2722 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2739 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_804 (ec11169_2319_1_2484 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_804 (ec11169_2319_1_2012 C m) (ec11169_2319_1_2484 sa C i m) (ec11169_2319_1_2729 sa C i m)

private theorem ec11169_2319_1_2740 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_876 (ec11169_2319_1_2584 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_876 (ec11169_2319_1_150 sa) (ec11169_2319_1_2584 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2726 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2743 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_808 (ec11169_2319_1_2501 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_808 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2501 sa C i m) (ec11169_2319_1_2733 sa C i m)

private theorem ec11169_2319_1_2744 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_897 (ec11169_2319_1_2607 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_897 (ec11169_2319_1_136 C) (ec11169_2319_1_2607 sa C i m) (ec11169_2319_1_2730 sa C i m)

private theorem ec11169_2319_1_2746 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_823 (ec11169_2319_1_2522 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_823 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2522 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2734 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2749 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_780 (ec11169_2319_1_2479 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_780 ec11169_2319_1_62 (ec11169_2319_1_2479 sa C i m) (ec11169_2319_1_2739 sa C i m)

private theorem ec11169_2319_1_2751 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_784 (ec11169_2319_1_2478 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_784 (ec11169_2319_1_2111 C m) (ec11169_2319_1_2478 sa C i m) (ec11169_2319_1_2743 sa C i m)

private theorem ec11169_2319_1_2752 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_842 (ec11169_2319_1_2541 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_842 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2541 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2740 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2754 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_805 (ec11169_2319_1_2494 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_805 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2494 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2746 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2756 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_887 (ec11169_2319_1_2583 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_887 (ec11169_2319_1_2027 C m) (ec11169_2319_1_2583 sa C i m) (ec11169_2319_1_2744 sa C i m)

private theorem ec11169_2319_1_2759 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_727 (ec11169_2319_1_2457 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_727 (ec11169_2319_1_2040 i) (ec11169_2319_1_2457 sa C i m) (ec11169_2319_1_2749 sa C i m)

private theorem ec11169_2319_1_2761 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_723 (ec11169_2319_1_2470 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_723 ec11169_2319_1_62 (ec11169_2319_1_2470 sa C i m) (ec11169_2319_1_2751 sa C i m)

private theorem ec11169_2319_1_2764 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_830 (ec11169_2319_1_2531 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_830 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2531 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2752 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2765 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_768 (ec11169_2319_1_2488 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_768 ec11169_2319_1_62 (ec11169_2319_1_2488 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2754 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2767 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_696 (ec11169_2319_1_2453 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_696 ec11169_2319_1_66 (ec11169_2319_1_2453 sa C i m) (ec11169_2319_1_2759 sa C i m)

private theorem ec11169_2319_1_2768 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_838 (ec11169_2319_1_2542 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_838 (ec11169_2319_1_2036 C m) (ec11169_2319_1_2542 sa C i m) (ec11169_2319_1_2756 sa C i m)

private theorem ec11169_2319_1_2771 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_693 (ec11169_2319_1_2464 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_693 ec11169_2319_1_66 (ec11169_2319_1_2464 sa C i m) (ec11169_2319_1_2761 sa C i m)

private theorem ec11169_2319_1_2773 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_660 (ec11169_2319_1_2445 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_660 ec11169_2319_1_64 (ec11169_2319_1_2445 sa C i m) (ec11169_2319_1_2767 sa C i m)

private theorem ec11169_2319_1_2775 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_734 (ec11169_2319_1_2469 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_734 (ec11169_2319_1_2040 i) (ec11169_2319_1_2469 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2765 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2776 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_807 (ec11169_2319_1_2495 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_807 (ec11169_2319_1_2113 C m) (ec11169_2319_1_2495 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2764 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2778 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_676 (ec11169_2319_1_2443 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_676 (ec11169_2319_1_2040 i) (ec11169_2319_1_2443 sa C i m) (ec11169_2319_1_2771 sa C i m)

private theorem ec11169_2319_1_2779 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_824 (ec11169_2319_1_2528 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_824 (ec11169_2319_1_2111 C m) (ec11169_2319_1_2528 sa C i m) (ec11169_2319_1_2768 sa C i m)

private theorem ec11169_2319_1_2781 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_647 (ec11169_2319_1_2412 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_647 (ec11169_2319_1_2005 i) (ec11169_2319_1_2412 sa C i m) (ec11169_2319_1_2773 sa C i m)

private theorem ec11169_2319_1_2783 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_699 (ec11169_2319_1_2463 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_699 ec11169_2319_1_66 (ec11169_2319_1_2463 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2775 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2784 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_772 (ec11169_2319_1_2489 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_772 ec11169_2319_1_62 (ec11169_2319_1_2489 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2776 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2785 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_629 (ec11169_2319_1_2426 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_629 ec11169_2319_1_64 (ec11169_2319_1_2426 sa C i m) (ec11169_2319_1_2778 sa C i m)

private theorem ec11169_2319_1_2787 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_601 (ec11169_2319_1_2403 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_601 ec11169_2319_1_65 (ec11169_2319_1_2403 sa C i m) (ec11169_2319_1_2781 sa C i m)

private theorem ec11169_2319_1_2788 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_806 (ec11169_2319_1_2523 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_806 ec11169_2319_1_62 (ec11169_2319_1_2523 sa C i m) (ec11169_2319_1_2779 sa C i m)

private theorem ec11169_2319_1_2790 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_667 (ec11169_2319_1_2454 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_667 ec11169_2319_1_64 (ec11169_2319_1_2454 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2783 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2791 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_726 (ec11169_2319_1_2486 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_726 ec11169_2319_1_66 (ec11169_2319_1_2486 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2784 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2793 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_599 (ec11169_2319_1_2411 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_599 ec11169_2319_1_65 (ec11169_2319_1_2411 sa C i m) (ec11169_2319_1_2785 sa C i m)

private theorem ec11169_2319_1_2796 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_583 (ec11169_2319_1_2393 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_583 ec11169_2319_1_591 (ec11169_2319_1_2393 sa C i m) (ec11169_2319_1_2787 sa C i m)

private theorem ec11169_2319_1_2797 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_771 (ec11169_2319_1_2509 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_771 ec11169_2319_1_66 (ec11169_2319_1_2509 sa C i m) (ec11169_2319_1_2788 sa C i m)

private theorem ec11169_2319_1_2798 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_639 (ec11169_2319_1_2435 K ec_h0 ec_h1 Q C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_639 (ec11169_2319_1_2005 i) (ec11169_2319_1_2435 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2790 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2801 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_590 (ec11169_2319_1_2390 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_590 (ec11169_2319_1_2005 i) (ec11169_2319_1_2390 sa C i m) (ec11169_2319_1_2793 sa C i m)

private theorem ec11169_2319_1_2803 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_550 (ec11169_2319_1_2368 sa i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_550 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2368 sa i m) (ec11169_2319_1_2796 sa C i m)

private theorem ec11169_2319_1_2804 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_707 (ec11169_2319_1_2480 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_707 ec11169_2319_1_64 (ec11169_2319_1_2480 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2791 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2805 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_606 (ec11169_2319_1_2414 K ec_h0 ec_h1 Q C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_606 ec11169_2319_1_65 (ec11169_2319_1_2414 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2798 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2807 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_549 (ec11169_2319_1_2382 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_549 ec11169_2319_1_591 (ec11169_2319_1_2382 sa C i m) (ec11169_2319_1_2801 sa C i m)

private theorem ec11169_2319_1_2809 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_739 (ec11169_2319_1_2498 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_739 ec11169_2319_1_64 (ec11169_2319_1_2498 sa C i m) (ec11169_2319_1_2797 sa C i m)

private theorem ec11169_2319_1_2810 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_533 (ec11169_2319_1_2364 sa i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_533 ec11169_2319_1_354 (ec11169_2319_1_2364 sa i m) (ec11169_2319_1_2803 sa C i m)

private theorem ec11169_2319_1_2811 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_662 (ec11169_2319_1_2473 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_662 ec11169_2319_1_65 (ec11169_2319_1_2473 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2804 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2814 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_595 (ec11169_2319_1_2400 K ec_h0 ec_h1 Q C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_595 (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) (ec11169_2319_1_2400 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2805 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2815 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_951 ec11169_2319_1_595) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_595 (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) (ec11169_2319_1_2400 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2805 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2816 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_528 (ec11169_2319_1_2361 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_528 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2361 sa C i m) (ec11169_2319_1_2807 sa C i m)

private theorem ec11169_2319_1_2817 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_462 (ec11169_2319_1_2338 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_462 (ec11169_2319_1_2026 m) (ec11169_2319_1_2338 sa i) (ec11169_2319_1_2810 sa C i m)

private theorem ec11169_2319_1_2818 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_705 (ec11169_2319_1_2493 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_705 ec11169_2319_1_65 (ec11169_2319_1_2493 sa C i m) (ec11169_2319_1_2809 sa C i m)

private theorem ec11169_2319_1_2821 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_625 (ec11169_2319_1_2452 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_625 (ec11169_2319_1_2040 i) (ec11169_2319_1_2452 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2811 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2822 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_413 (ec11169_2319_1_2324 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_413 ec11169_2319_1_214 (ec11169_2319_1_2324 sa i) (ec11169_2319_1_2817 sa C i m)

private theorem ec11169_2319_1_2823 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_473 (ec11169_2319_1_2349 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_473 ec11169_2319_1_354 (ec11169_2319_1_2349 sa C i m) (ec11169_2319_1_2816 sa C i m)

private theorem ec11169_2319_1_2824 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_556 (ec11169_2319_1_2381 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_556 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2381 C m) (ec11169_2319_1_2814 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2827 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_928 ec11169_2319_1_335) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2588 sa C i m ec11169_2319_1_335 ec11169_2319_1_615 (ec11169_2319_1_2282 sa i) (ec11169_2319_1_2822 sa C i m)

private theorem ec11169_2319_1_2828 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_335 (ec11169_2319_1_2282 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_335 ec11169_2319_1_615 (ec11169_2319_1_2282 sa i) (ec11169_2319_1_2822 sa C i m)

private theorem ec11169_2319_1_2829 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_673 (ec11169_2319_1_2477 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_673 (ec11169_2319_1_2040 i) (ec11169_2319_1_2477 sa C i m) (ec11169_2319_1_2818 sa C i m)

private theorem ec11169_2319_1_2830 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_417 (ec11169_2319_1_2341 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_417 ec11169_2319_1_214 (ec11169_2319_1_2341 sa C i m) (ec11169_2319_1_2823 sa C i m)

private theorem ec11169_2319_1_2831 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_516 (ec11169_2319_1_2363 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_516 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2363 C m) (ec11169_2319_1_2824 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2832 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_612 (ec11169_2319_1_2423 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_612 (ec11169_2319_1_2005 i) (ec11169_2319_1_2423 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2821 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2836 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_166 (ec11169_2319_1_2238 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_166 (ec11169_2319_1_150 sa) (ec11169_2319_1_2238 sa i) (ec11169_2319_1_2828 sa C i m)

private theorem ec11169_2319_1_2837 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_310 (ec11169_2319_1_2334 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_310 ec11169_2319_1_615 (ec11169_2319_1_2334 sa C i m) (ec11169_2319_1_2830 sa C i m)

private theorem ec11169_2319_1_2838 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_922 ec11169_2319_1_310) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2609 sa C i m ec11169_2319_1_310 ec11169_2319_1_615 (ec11169_2319_1_2334 sa C i m) (ec11169_2319_1_2830 sa C i m)

private theorem ec11169_2319_1_2839 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_486 (ec11169_2319_1_2335 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_486 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2335 C m) (ec11169_2319_1_2831 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2843 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_645 (ec11169_2319_1_2462 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_645 (ec11169_2319_1_2005 i) (ec11169_2319_1_2462 sa C i m) (ec11169_2319_1_2829 sa C i m)

private theorem ec11169_2319_1_2844 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_585 (ec11169_2319_1_2379 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_585 (ec11169_2319_1_2136 C m) (ec11169_2319_1_2379 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2832 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2845 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_97 (ec11169_2319_1_2119 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_97 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2119 sa i) (ec11169_2319_1_2836 sa C i m)

private theorem ec11169_2319_1_2847 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_195 (ec11169_2319_1_2241 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_195 (ec11169_2319_1_2026 m) (ec11169_2319_1_2241 sa C i m) (ec11169_2319_1_2837 sa C i m)

private theorem ec11169_2319_1_2848 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_436 (ec11169_2319_1_2304 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_436 ec11169_2319_1_354 (ec11169_2319_1_2304 C m) (ec11169_2319_1_2839 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2850 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) ec11169_2319_1_54 ec11169_2319_1_443 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2594 sa C i m ec11169_2319_1_54 (ec11169_2319_1_2062 sa i) ec11169_2319_1_443 (ec11169_2319_1_2845 sa C i m)

private theorem ec11169_2319_1_2851 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_547 (ec11169_2319_1_2366 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_547 (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) (ec11169_2319_1_2366 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2844 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2852 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_985 ec11169_2319_1_547) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_547 (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) (ec11169_2319_1_2366 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2844 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2855 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_602 (ec11169_2319_1_2428 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_602 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2428 sa C i m) (ec11169_2319_1_2843 sa C i m)

private theorem ec11169_2319_1_2856 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_96 (ec11169_2319_1_2117 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_96 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2117 sa i) (ec11169_2319_1_2847 sa C i m)

private theorem ec11169_2319_1_2858 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_341 (ec11169_2319_1_2258 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_341 ec11169_2319_1_214 (ec11169_2319_1_2258 C m) (ec11169_2319_1_2848 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2859 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_928 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2588 sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70369447866448437828)) (ec11169_2319_1_2850 sa C i m)

private theorem ec11169_2319_1_2860 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_928 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2590 sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70369447866448437828)) (ec11169_2319_1_2850 sa C i m)

private theorem ec11169_2319_1_2862 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) ec11169_2319_1_41 ec11169_2319_1_377 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2610 sa C i m ec11169_2319_1_41 (ec11169_2319_1_2062 sa i) ec11169_2319_1_377 (ec11169_2319_1_2856 sa C i m)

private theorem ec11169_2319_1_2865 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_527 (ec11169_2319_1_2350 sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_527 (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_2350 sa C i m) (ec11169_2319_1_2851 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2866 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_584 (ec11169_2319_1_2413 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_584 (ec11169_2319_1_717 C) (ec11169_2319_1_2413 sa C i m) (ec11169_2319_1_2855 sa C i m)

private theorem ec11169_2319_1_2867 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) (ec11169_2319_1_717 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_1034 ec11169_2319_1_584) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2667 sa C i m ec11169_2319_1_584 (ec11169_2319_1_717 C) (ec11169_2319_1_2413 sa C i m) (ec11169_2319_1_2855 sa C i m)

private theorem ec11169_2319_1_2868 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_192 (ec11169_2319_1_2223 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_192 ec11169_2319_1_615 (ec11169_2319_1_2223 C m) (ec11169_2319_1_2858 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2869 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_951 ec11169_2319_1_192) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_192 ec11169_2319_1_615 (ec11169_2319_1_2223 C m) (ec11169_2319_1_2858 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2871 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_922 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2608 sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14073889573289688692)) (ec11169_2319_1_2862 sa C i m)

private theorem ec11169_2319_1_2872 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_922 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2609 sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14073889573289688692)) (ec11169_2319_1_2862 sa C i m)

private theorem ec11169_2319_1_2873 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_468 (ec11169_2319_1_2343 sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_468 ec11169_2319_1_354 (ec11169_2319_1_2343 sa C i m) (ec11169_2319_1_2865 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2874 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_81 (ec11169_2319_1_2122 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_81 (ec11169_2319_1_2026 m) (ec11169_2319_1_2122 C m) (ec11169_2319_1_2868 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2875 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_561 (ec11169_2319_1_2402 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_561 ec11169_2319_1_354 (ec11169_2319_1_2402 sa C i m) (ec11169_2319_1_2866 sa C i m)

private theorem ec11169_2319_1_2876 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_42 ec11169_2319_1_359 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2630 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_42 (ec11169_2319_1_2045 C m) ec11169_2319_1_359 (ec11169_2319_1_2874 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2877 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_365 (ec11169_2319_1_2268 sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_365 (ec11169_2319_1_2026 m) (ec11169_2319_1_2268 sa C i m) (ec11169_2319_1_2873 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2878 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_523 (ec11169_2319_1_2377 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_523 (ec11169_2319_1_2026 m) (ec11169_2319_1_2377 sa C i m) (ec11169_2319_1_2875 sa C i m)

private theorem ec11169_2319_1_2879 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_951 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060119302144)) (ec11169_2319_1_2876 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2880 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_951 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060119302144)) (ec11169_2319_1_2876 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2881 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_322 (ec11169_2319_1_2237 sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_322 ec11169_2319_1_214 (ec11169_2319_1_2237 sa C i m) (ec11169_2319_1_2877 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2882 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_127) (Nat.mul (nat_lit 1048576) ec11169_2319_1_987) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2633 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_127 ec11169_2319_1_987 (nat_lit 1048576) (ec11169_2319_1_2879 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2883 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_478 (ec11169_2319_1_2359 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_478 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2359 sa C i m) (ec11169_2319_1_2878 sa C i m)

private theorem ec11169_2319_1_2884 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_187 (ec11169_2319_1_2115 sa i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_187 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2115 sa i) (ec11169_2319_1_2881 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2885 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_434 (ec11169_2319_1_2325 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_434 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2325 C m) (ec11169_2319_1_2883 sa C i m)

private theorem ec11169_2319_1_2886 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_72 ec11169_2319_1_852 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_72 (ec11169_2319_1_2062 sa i) ec11169_2319_1_852 (ec11169_2319_1_2884 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2887 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_2 ec11169_2319_1_446 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2653 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_2 ec11169_2319_1_615 ec11169_2319_1_446 (ec11169_2319_1_2886 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2888 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_985 ec11169_2319_1_2) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_2 ec11169_2319_1_615 ec11169_2319_1_446 (ec11169_2319_1_2886 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2889 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_270 (ec11169_2319_1_2286 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_270 ec11169_2319_1_214 (ec11169_2319_1_2286 C m) (ec11169_2319_1_2885 sa C i m)

private theorem ec11169_2319_1_2890 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_985 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 144116629230066974466048)) (ec11169_2319_1_2887 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2891 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_985 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 144116629230066974466048)) (ec11169_2319_1_2887 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2892 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_148 (ec11169_2319_1_2252 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_148 ec11169_2319_1_615 (ec11169_2319_1_2252 C m) (ec11169_2319_1_2889 sa C i m)

private theorem ec11169_2319_1_2893 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_1034 ec11169_2319_1_148) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2666 sa C i m ec11169_2319_1_148 ec11169_2319_1_615 (ec11169_2319_1_2252 C m) (ec11169_2319_1_2889 sa C i m)

private theorem ec11169_2319_1_2894 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_80 (ec11169_2319_1_2161 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_80 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2161 C m) (ec11169_2319_1_2892 sa C i m)

private theorem ec11169_2319_1_2895 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) ec11169_2319_1_10 (ec11169_2319_1_2120 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2670 sa C i m ec11169_2319_1_10 ec11169_2319_1_127 (ec11169_2319_1_2120 C m) (ec11169_2319_1_2894 sa C i m)

private theorem ec11169_2319_1_2896 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_1034 ec11169_2319_1_10) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2667 sa C i m ec11169_2319_1_10 ec11169_2319_1_127 (ec11169_2319_1_2120 C m) (ec11169_2319_1_2894 sa C i m)

private theorem ec11169_2319_1_2897 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_1034 ec11169_2319_1_10) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2666 sa C i m ec11169_2319_1_10 ec11169_2319_1_127 (ec11169_2319_1_2120 C m) (ec11169_2319_1_2894 sa C i m)

private theorem ec11169_2319_1_2900 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.mul (Nat.succ (nat_lit 2559)) ec11169_2319_1_1452) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2601 sa C i m ec11169_2319_1_1452 Bool.false (nat_lit 2559) (ec11169_2319_1_2595 sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1033 ec11169_2319_1_974 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_97 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2119 sa i) (ec11169_2319_1_2836 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_54 (ec11169_2319_1_2062 sa i) ec11169_2319_1_443 (ec11169_2319_1_2845 sa C i m)) (ec11169_2319_1_2461 sa i))

private theorem ec11169_2319_1_2901 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_214 ec11169_2319_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_989 ec11169_2319_1_1131) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2620 sa C i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_989 ec11169_2319_1_1131 (ec11169_2319_1_2623 sa C i m (nat_lit 100000) (ec11169_2319_1_2872 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_417 ec11169_2319_1_214 (ec11169_2319_1_2341 sa C i m) (ec11169_2319_1_2823 sa C i m))

private theorem ec11169_2319_1_2902 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_989 ec11169_2319_1_1131) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2901 sa C i m ec11169_2319_1_656

private theorem ec11169_2319_1_2903 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.mul (Nat.succ (nat_lit 424)) ec11169_2319_1_1467) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2601 sa C i m ec11169_2319_1_1467 Bool.true (nat_lit 424) (ec11169_2319_1_2597 sa C i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_986 ec11169_2319_1_1123 (ec11169_2319_1_2605 sa C i m (nat_lit 69) (ec11169_2319_1_2859 sa C i m)) (ec11169_2319_1_2600 sa C i m ec11169_2319_1_615 ec11169_2319_1_1090 (nat_lit 100) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_335 ec11169_2319_1_615 (ec11169_2319_1_2282 sa i) (ec11169_2319_1_2822 sa C i m))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)

private theorem ec11169_2319_1_2904 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 274877906943)) ec11169_2319_1_1630) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1630 Bool.true (nat_lit 274877906943) (ec11169_2319_1_2673 sa C i m (ec11169_2319_1_717 C) (ec11169_2319_1_2040 i) ec11169_2319_1_1257 ec11169_2319_1_1310 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_584 (ec11169_2319_1_717 C) (ec11169_2319_1_2413 sa C i m) (ec11169_2319_1_2855 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_673 (ec11169_2319_1_2040 i) (ec11169_2319_1_2477 sa C i m) (ec11169_2319_1_2818 sa C i m)) (ec11169_2319_1_753 C (nat_lit 0) (ec11169_2319_1_2040 i) (ec11169_2319_1_755 C (nat_lit 0) (ec11169_2319_1_2005 i) (ec11169_2319_1_2250 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))

private theorem ec11169_2319_1_2905 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_2136 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1205 ec11169_2319_1_1235) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2660 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_2136 C m) ec11169_2319_1_1205 ec11169_2319_1_1235 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_527 (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_2350 sa C i m) (ec11169_2319_1_2851 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_585 (ec11169_2319_1_2136 C m) (ec11169_2319_1_2379 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2832 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2907 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec11169_2319_1_1550) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1550 Bool.false (nat_lit 26214399) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1073 ec11169_2319_1_1332 (ec11169_2319_1_2888 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_726 ec11169_2319_1_66 (ec11169_2319_1_2486 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2784 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec11169_2319_1_2908 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1381 → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1457 ec11169_2319_1_1381) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2171 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1457 ec11169_2319_1_1381 (ec11169_2319_1_2618 sa C i m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1016 ec11169_2319_1_1060 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_96 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2117 sa i) (ec11169_2319_1_2847 sa C i m)) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_195 (ec11169_2319_1_2026 m) (ec11169_2319_1_2241 sa C i m) (ec11169_2319_1_2837 sa C i m)))

private theorem ec11169_2319_1_2910 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1643 ec11169_2319_1_1837) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1643 ec11169_2319_1_1837 Bool.false Bool.false (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1631 Bool.false (nat_lit 4194303) (ec11169_2319_1_2679 sa C i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1327 ec11169_2319_1_1241 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_705 ec11169_2319_1_65 (ec11169_2319_1_2493 sa C i m) (ec11169_2319_1_2809 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_561 ec11169_2319_1_354 (ec11169_2319_1_2402 sa C i m) (ec11169_2319_1_2866 sa C i m)) ec11169_2319_1_582))

private theorem ec11169_2319_1_2912 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1836 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1456 ec11169_2319_1_1836) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1456 ec11169_2319_1_1836 Bool.false Bool.false (ec11169_2319_1_2900 sa C i m)

private theorem ec11169_2319_1_2913 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1803 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1478 ec11169_2319_1_1803) (Bool.or Bool.true Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1478 ec11169_2319_1_1803 Bool.true Bool.true (ec11169_2319_1_2903 sa C i m)

private theorem ec11169_2319_1_2914 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.mul (Nat.succ (nat_lit 35184372088831)) ec11169_2319_1_1464) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2619 sa C i m ec11169_2319_1_1464 Bool.false (nat_lit 35184372088831) (ec11169_2319_1_2902 sa C i m)

private theorem ec11169_2319_1_2916 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1642 ec11169_2319_1_1503) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1642 ec11169_2319_1_1503 Bool.true Bool.false (ec11169_2319_1_2904 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2919 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1567 ec11169_2319_1_1809) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1567 ec11169_2319_1_1809 Bool.false Bool.false (ec11169_2319_1_2907 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2920 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_66 ec11169_2319_1_615 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1152 ec11169_2319_1_1367) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2679 sa C i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1152 ec11169_2319_1_1367 (ec11169_2319_1_2893 sa C i m) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_771 ec11169_2319_1_66 (ec11169_2319_1_2509 sa C i m) (ec11169_2319_1_2788 sa C i m))

private theorem ec11169_2319_1_2921 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1152 ec11169_2319_1_1367) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2920 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec11169_2319_1_2922 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1795 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1476 ec11169_2319_1_1795) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1476 ec11169_2319_1_1795 Bool.false Bool.false (ec11169_2319_1_2914 sa C i m)

private theorem ec11169_2319_1_2923 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT ec11169_2319_1_222 ec11169_2319_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_983 ec11169_2319_1_1128) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2617 sa C i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_983 ec11169_2319_1_1128 (ec11169_2319_1_2623 sa C i m (nat_lit 69) (ec11169_2319_1_2872 sa C i m)) (ec11169_2319_1_2614 sa C i m ec11169_2319_1_615 ec11169_2319_1_1104 (nat_lit 100) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_310 ec11169_2319_1_615 (ec11169_2319_1_2334 sa C i m) (ec11169_2319_1_2830 sa C i m)))

private theorem ec11169_2319_1_2924 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_983 ec11169_2319_1_1128) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2923 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec11169_2319_1_2926 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2033 C m) ec11169_2319_1_255) (Nat.add ec11169_2319_1_1197 ec11169_2319_1_1011) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2638 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2033 C m) ec11169_2319_1_255 ec11169_2319_1_1197 ec11169_2319_1_1011 (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_516 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2363 C m) (ec11169_2319_1_2824 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2882 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2927 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 20971519)) ec11169_2319_1_1596) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1596 Bool.false (nat_lit 20971519) (ec11169_2319_1_2921 sa C i m)

private theorem ec11169_2319_1_2928 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.mul (Nat.succ (nat_lit 84)) ec11169_2319_1_1462) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2619 sa C i m ec11169_2319_1_1462 Bool.true (nat_lit 84) (ec11169_2319_1_2924 sa C i m)

private theorem ec11169_2319_1_2930 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE ec11169_2319_1_635 ec11169_2319_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1105 ec11169_2319_1_1336) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2663 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1105 ec11169_2319_1_1336 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_1073 (nat_lit 594) (ec11169_2319_1_2888 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2654 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_64 ec11169_2319_1_1309 (nat_lit 256) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_707 ec11169_2319_1_64 (ec11169_2319_1_2480 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2791 K ec_h0 ec_h1 Q sa C i m)))

private theorem ec11169_2319_1_2931 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1105 ec11169_2319_1_1336) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2930 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_457

private theorem ec11169_2319_1_2932 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_65 ec11169_2319_1_384 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1674 ec11169_2319_1_1295) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1674 ec11169_2319_1_1295 (ec11169_2319_1_2657 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1344 ec11169_2319_1_1338 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_66 ec11169_2319_1_1334 (nat_lit 5) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_726 ec11169_2319_1_66 (ec11169_2319_1_2486 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2784 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_772 ec11169_2319_1_62 (ec11169_2319_1_2489 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2776 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_662 ec11169_2319_1_65 (ec11169_2319_1_2473 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2804 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2933 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1674 ec11169_2319_1_1295) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2932 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_450

private theorem ec11169_2319_1_2935 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_1977 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1224 ec11169_2319_1_1227) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2663 K ec_h0 ec_h1 Q sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_1977 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) ec11169_2319_1_1224 ec11169_2319_1_1227 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1977 K ec_h0 ec_h1 Q) ec11169_2319_1_1209 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) ec11169_2319_1_1209 (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_527 (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_2350 sa C i m) (ec11169_2319_1_2851 K ec_h0 ec_h1 Q sa C i m)))) (ec11169_2319_1_2852 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2936 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1224 ec11169_2319_1_1227) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2935 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1985 K ec_h0 ec_h1 Q (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_754 K ec_h0 ec_h1 Q ec11169_2319_1_355 (ec11169_2319_1_1976 K ec_h0 ec_h1 Q) (ec11169_2319_1_1981 K ec_h0 ec_h1 Q))).2

private theorem ec11169_2319_1_2937 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1304 ec11169_2319_1_1499) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2597 sa C i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1304 ec11169_2319_1_1499 (ec11169_2319_1_2598 sa C i m (ec11169_2319_1_2040 i) ec11169_2319_1_1289 (nat_lit 65536) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_727 (ec11169_2319_1_2040 i) (ec11169_2319_1_2457 sa C i m) (ec11169_2319_1_2749 sa C i m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2591 sa C i m) (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1233 ec11169_2319_1_993 (ec11169_2319_1_2590 sa C i m ec11169_2319_1_647 (ec11169_2319_1_2005 i) (ec11169_2319_1_2412 sa C i m) (ec11169_2319_1_2773 sa C i m)) (ec11169_2319_1_2600 sa C i m ec11169_2319_1_127 ec11169_2319_1_955 (nat_lit 1048576) (ec11169_2319_1_2860 sa C i m)))

private theorem ec11169_2319_1_2939 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1797 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1479 ec11169_2319_1_1797) (Bool.or Bool.true Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1479 ec11169_2319_1_1797 Bool.true Bool.true (ec11169_2319_1_2928 sa C i m)

private theorem ec11169_2319_1_2940 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1612 ec11169_2319_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1612 ec11169_2319_1_1811 Bool.false Bool.false (ec11169_2319_1_2927 sa C i m)

private theorem ec11169_2319_1_2941 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1304 ec11169_2319_1_1499) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2937 sa C i m (ec11169_2319_1_2046 i (ec11169_2319_1_2029 i (ec11169_2319_1_2038 i (ec11169_2319_1_2025 i (ec11169_2319_1_2201 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))))

private theorem ec11169_2319_1_2943 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 102399)) ec11169_2319_1_1564) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1564 Bool.false (nat_lit 102399) (ec11169_2319_1_2931 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2944 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 5242879)) ec11169_2319_1_1775) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1775 Bool.false (nat_lit 5242879) (ec11169_2319_1_2933 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2947 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1684 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1563 ec11169_2319_1_1684) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1563 ec11169_2319_1_1684 Bool.false Bool.true (ec11169_2319_1_2936 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2948 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1457 ec11169_2319_1_1381) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2908 sa C i m (ec11169_2319_1_2608 sa C i m ec11169_2319_1_882 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2544 sa C i m) (ec11169_2319_1_2698 sa C i m))

private theorem ec11169_2319_1_2949 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.mul (Nat.succ (nat_lit 2559)) ec11169_2319_1_1740) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2601 sa C i m ec11169_2319_1_1740 Bool.true (nat_lit 2559) (ec11169_2319_1_2941 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2950 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1776 ec11169_2319_1_1573) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1776 ec11169_2319_1_1573 Bool.false Bool.false (ec11169_2319_1_2944 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2951 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE ec11169_2319_1_635 ec11169_2319_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1178 ec11169_2319_1_1363) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2674 sa C i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1178 ec11169_2319_1_1363 (ec11169_2319_1_2676 sa C i m ec11169_2319_1_615 ec11169_2319_1_1152 (nat_lit 594) (ec11169_2319_1_2893 sa C i m)) (ec11169_2319_1_2677 sa C i m ec11169_2319_1_64 ec11169_2319_1_1348 (nat_lit 256) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_739 ec11169_2319_1_64 (ec11169_2319_1_2498 sa C i m) (ec11169_2319_1_2797 sa C i m)))

private theorem ec11169_2319_1_2952 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1178 ec11169_2319_1_1363) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2951 sa C i m ec11169_2319_1_457

private theorem ec11169_2319_1_2953 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1814 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1742 ec11169_2319_1_1814) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1742 ec11169_2319_1_1814 Bool.true Bool.false (ec11169_2319_1_2949 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2955 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE ec11169_2319_1_353 (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1181 ec11169_2319_1_1227) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2663 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_353 (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) ec11169_2319_1_1181 ec11169_2319_1_1227 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_214 ec11169_2319_1_1160 (nat_lit 1048576) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_322 ec11169_2319_1_214 (ec11169_2319_1_2237 sa C i m) (ec11169_2319_1_2877 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2852 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2956 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_214 ec11169_2319_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1035 ec11169_2319_1_1129) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_1035 ec11169_2319_1_1129 (ec11169_2319_1_2642 K ec_h0 ec_h1 Q sa C i m (nat_lit 100000) (ec11169_2319_1_2880 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_341 ec11169_2319_1_214 (ec11169_2319_1_2258 C m) (ec11169_2319_1_2848 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2957 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1035 ec11169_2319_1_1129) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2956 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_656

private theorem ec11169_2319_1_2958 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1457 ec11169_2319_1_1381) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2948 sa C i m (ec11169_2319_1_2688 C m)

private theorem ec11169_2319_1_2959 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1181 ec11169_2319_1_1227) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2955 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1985 K ec_h0 ec_h1 Q ec11169_2319_1_214 (ec11169_2319_1_752 K ec_h0 ec_h1 Q ec11169_2319_1_355 (ec11169_2319_1_1976 K ec_h0 ec_h1 Q) (ec11169_2319_1_1981 K ec_h0 ec_h1 Q))).1

private theorem ec11169_2319_1_2960 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_65 ec11169_2319_1_384 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1694 ec11169_2319_1_1326) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2679 sa C i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1694 ec11169_2319_1_1326 (ec11169_2319_1_2671 sa C i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1379 ec11169_2319_1_1378 (ec11169_2319_1_2676 sa C i m ec11169_2319_1_66 ec11169_2319_1_1357 (nat_lit 5) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_771 ec11169_2319_1_66 (ec11169_2319_1_2509 sa C i m) (ec11169_2319_1_2788 sa C i m))) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_806 ec11169_2319_1_62 (ec11169_2319_1_2523 sa C i m) (ec11169_2319_1_2779 sa C i m))) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_705 ec11169_2319_1_65 (ec11169_2319_1_2493 sa C i m) (ec11169_2319_1_2809 sa C i m))

private theorem ec11169_2319_1_2961 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1694 ec11169_2319_1_1326) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2960 sa C i m ec11169_2319_1_450

private theorem ec11169_2319_1_2962 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m))) (Nat.add ec11169_2319_1_1027 ec11169_2319_1_1049) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2632 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1027 ec11169_2319_1_1049 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_42 (ec11169_2319_1_2045 C m) ec11169_2319_1_359 (ec11169_2319_1_2874 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_81 (ec11169_2319_1_2026 m) (ec11169_2319_1_2122 C m) (ec11169_2319_1_2868 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2965 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 81919)) ec11169_2319_1_1605) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1605 Bool.false (nat_lit 81919) (ec11169_2319_1_2952 sa C i m)

private theorem ec11169_2319_1_2966 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 23611832414348225019903)) ec11169_2319_1_1472) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1472 Bool.false (nat_lit 23611832414348225019903) (ec11169_2319_1_2957 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2967 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.mul (Nat.succ (nat_lit 127)) ec11169_2319_1_1733) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2619 sa C i m ec11169_2319_1_1733 Bool.false (nat_lit 127) (ec11169_2319_1_2958 sa C i m)

private theorem ec11169_2319_1_2968 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 343597383678)) ec11169_2319_1_1530) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1530 Bool.false (nat_lit 343597383678) (ec11169_2319_1_2959 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2969 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 4194303)) ec11169_2319_1_1785) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1785 Bool.false (nat_lit 4194303) (ec11169_2319_1_2961 sa C i m)

private theorem ec11169_2319_1_2971 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1355 → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1460 ec11169_2319_1_1355) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2171 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1460 ec11169_2319_1_1355 (ec11169_2319_1_2962 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2972 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2005 i) ec11169_2319_1_255) (Nat.add ec11169_2319_1_1248 ec11169_2319_1_1058) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1248 ec11169_2319_1_1058 (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_612 (ec11169_2319_1_2005 i) (ec11169_2319_1_2423 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2821 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2654 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_127 ec11169_2319_1_1007 (nat_lit 1048576) (ec11169_2319_1_2891 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2974 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1738 ec11169_2319_1_1615) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1738 ec11169_2319_1_1615 Bool.false Bool.false (ec11169_2319_1_2967 sa C i m)

private theorem ec11169_2319_1_2975 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1712 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1481 ec11169_2319_1_1712) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1481 ec11169_2319_1_1712 Bool.false Bool.false (ec11169_2319_1_2966 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2976 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT ec11169_2319_1_222 ec11169_2319_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1030 ec11169_2319_1_1122) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2636 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_1030 ec11169_2319_1_1122 (ec11169_2319_1_2642 K ec_h0 ec_h1 Q sa C i m (nat_lit 69) (ec11169_2319_1_2880 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2633 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_1092 (nat_lit 100) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_192 ec11169_2319_1_615 (ec11169_2319_1_2223 C m) (ec11169_2319_1_2858 K ec_h0 ec_h1 Q sa C i m)))

private theorem ec11169_2319_1_2977 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1030 ec11169_2319_1_1122) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2976 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec11169_2319_1_2978 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1624 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1789 ec11169_2319_1_1624) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1789 ec11169_2319_1_1624 Bool.false Bool.false (ec11169_2319_1_2969 sa C i m)

private theorem ec11169_2319_1_2980 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1579 ec11169_2319_1_1603) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1579 ec11169_2319_1_1603 Bool.false Bool.true (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1570 Bool.false (nat_lit 2559) (ec11169_2319_1_2595 sa C i m (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_978 ec11169_2319_1_1398 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_54 (ec11169_2319_1_2062 sa i) ec11169_2319_1_443 (ec11169_2319_1_2845 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_896 (ec11169_2319_1_2004 m) (ec11169_2319_1_2548 sa C i m) (ec11169_2319_1_2592 sa C i m)) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1587 Bool.true (nat_lit 167772159) (ec11169_2319_1_2597 sa C i m ec11169_2319_1_591 (ec11169_2319_1_2040 i) ec11169_2319_1_1202 ec11169_2319_1_1293 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_583 ec11169_2319_1_591 (ec11169_2319_1_2393 sa C i m) (ec11169_2319_1_2787 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_727 (ec11169_2319_1_2040 i) (ec11169_2319_1_2457 sa C i m) (ec11169_2319_1_2749 sa C i m)) (ec11169_2319_1_2077 i (ec11169_2319_1_2035 i (ec11169_2319_1_2201 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))))

private theorem ec11169_2319_1_2981 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 57042534399)) ec11169_2319_1_1473) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1473 Bool.true (nat_lit 57042534399) (ec11169_2319_1_2977 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2985 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m))) (Nat.add ec11169_2319_1_1126 ec11169_2319_1_1176) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2657 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1126 ec11169_2319_1_1176 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_187 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2115 sa i) (ec11169_2319_1_2881 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_365 (ec11169_2319_1_2026 m) (ec11169_2319_1_2268 sa C i m) (ec11169_2319_1_2873 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2986 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1812 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1484 ec11169_2319_1_1812) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1484 ec11169_2319_1_1812 Bool.true Bool.true (ec11169_2319_1_2981 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2990 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m))) (Nat.add ec11169_2319_1_1203 ec11169_2319_1_1219) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2671 sa C i m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1203 ec11169_2319_1_1219 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_478 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2359 sa C i m) (ec11169_2319_1_2878 sa C i m)) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_523 (ec11169_2319_1_2026 m) (ec11169_2319_1_2377 sa C i m) (ec11169_2319_1_2875 sa C i m))

private theorem ec11169_2319_1_2991 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1439 → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1498 ec11169_2319_1_1439) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2171 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1498 ec11169_2319_1_1439 (ec11169_2319_1_2985 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2992 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE ec11169_2319_1_353 (ec11169_2319_1_717 C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1194 ec11169_2319_1_1265) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2674 sa C i m ec11169_2319_1_353 (ec11169_2319_1_717 C) ec11169_2319_1_1194 ec11169_2319_1_1265 (ec11169_2319_1_2676 sa C i m ec11169_2319_1_214 ec11169_2319_1_1177 (nat_lit 1048576) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_270 ec11169_2319_1_214 (ec11169_2319_1_2286 C m) (ec11169_2319_1_2885 sa C i m))) (ec11169_2319_1_2867 sa C i m)

private theorem ec11169_2319_1_2993 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1194 ec11169_2319_1_1265) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2992 sa C i m (ec11169_2319_1_744 C ec11169_2319_1_214 (ec11169_2319_1_728 C ec11169_2319_1_355 (ec11169_2319_1_232 C) (ec11169_2319_1_1395 C))).1

private theorem ec11169_2319_1_2995 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1146 → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1551 ec11169_2319_1_1146) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2171 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1551 ec11169_2319_1_1146 (ec11169_2319_1_2990 sa C i m)

private theorem ec11169_2319_1_2996 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2669 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2005 i) ec11169_2319_1_255) (Nat.add ec11169_2319_1_1299 ec11169_2319_1_1121) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2678 sa C i m (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1299 ec11169_2319_1_1121 (ec11169_2319_1_2667 sa C i m ec11169_2319_1_645 (ec11169_2319_1_2005 i) (ec11169_2319_1_2462 sa C i m) (ec11169_2319_1_2829 sa C i m)) (ec11169_2319_1_2677 sa C i m ec11169_2319_1_127 ec11169_2319_1_1096 (nat_lit 1048576) (ec11169_2319_1_2896 sa C i m))

private theorem ec11169_2319_1_2998 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1267 ec11169_2319_1_1489) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2617 sa C i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1267 ec11169_2319_1_1489 (ec11169_2319_1_2616 sa C i m (ec11169_2319_1_2040 i) ec11169_2319_1_1261 (nat_lit 65536) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_676 (ec11169_2319_1_2040 i) (ec11169_2319_1_2443 sa C i m) (ec11169_2319_1_2771 sa C i m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2611 sa C i m) (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1212 ec11169_2319_1_970 (ec11169_2319_1_2608 sa C i m ec11169_2319_1_590 (ec11169_2319_1_2005 i) (ec11169_2319_1_2390 sa C i m) (ec11169_2319_1_2793 sa C i m)) (ec11169_2319_1_2614 sa C i m ec11169_2319_1_127 ec11169_2319_1_952 (nat_lit 1048576) (ec11169_2319_1_2871 sa C i m)))

private theorem ec11169_2319_1_2999 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 274877906942)) ec11169_2319_1_1560) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1560 Bool.false (nat_lit 274877906942) (ec11169_2319_1_2993 sa C i m)

private theorem ec11169_2319_1_3000 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1267 ec11169_2319_1_1489) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2998 sa C i m (ec11169_2319_1_2046 i (ec11169_2319_1_2358 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_3001 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1644 ec11169_2319_1_1549) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1644 ec11169_2319_1_1549 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1632 Bool.false (nat_lit 511) (ec11169_2319_1_2595 sa C i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1406 ec11169_2319_1_1162 (ec11169_2319_1_2598 sa C i m (ec11169_2319_1_2004 m) ec11169_2319_1_1393 (nat_lit 5) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_896 (ec11169_2319_1_2004 m) (ec11169_2319_1_2548 sa C i m) (ec11169_2319_1_2592 sa C i m))) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_462 (ec11169_2319_1_2026 m) (ec11169_2319_1_2338 sa i) (ec11169_2319_1_2810 sa C i m)) (ec11169_2319_1_2518 m))) (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1524 Bool.false (nat_lit 2559) (ec11169_2319_1_2595 sa C i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1214 ec11169_2319_1_1172 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_601 ec11169_2319_1_65 (ec11169_2319_1_2403 sa C i m) (ec11169_2319_1_2781 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_533 ec11169_2319_1_354 (ec11169_2319_1_2364 sa i m) (ec11169_2319_1_2803 sa C i m)) ec11169_2319_1_582))

private theorem ec11169_2319_1_3003 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2061 sa i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1506 ec11169_2319_1_1021) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2595 sa C i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_1506 ec11169_2319_1_1021 (ec11169_2319_1_2599 sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1074 ec11169_2319_1_1234 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_166 (ec11169_2319_1_150 sa) (ec11169_2319_1_2238 sa i) (ec11169_2319_1_2828 sa C i m)) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_647 (ec11169_2319_1_2005 i) (ec11169_2319_1_2412 sa C i m) (ec11169_2319_1_2773 sa C i m))) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_97 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2119 sa i) (ec11169_2319_1_2836 sa C i m))

private theorem ec11169_2319_1_3005 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1506 ec11169_2319_1_1021) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3003 sa C i m (ec11169_2319_1_2123 sa i (ec11169_2319_1_2351 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_3006 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.mul (Nat.succ (nat_lit 511)) ec11169_2319_1_1726) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2619 sa C i m ec11169_2319_1_1726 Bool.true (nat_lit 511) (ec11169_2319_1_3000 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3007 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2030 C m) (ec11169_2319_1_2071 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1054 ec11169_2319_1_1269) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2674 sa C i m (ec11169_2319_1_2030 C m) (ec11169_2319_1_2071 C m) ec11169_2319_1_1054 ec11169_2319_1_1269 (ec11169_2319_1_2666 sa C i m (nat_lit 1) (ec11169_2319_1_2030 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115293303383969707753472)) (ec11169_2319_1_2895 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_602 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2428 sa C i m) (ec11169_2319_1_2843 sa C i m))

private theorem ec11169_2319_1_3008 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1802 ec11169_2319_1_1857) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1802 ec11169_2319_1_1857 Bool.false Bool.false (ec11169_2319_1_3001 sa C i m)

private theorem ec11169_2319_1_3009 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1321 ec11169_2319_1_1505) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2636 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1321 ec11169_2319_1_1505 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2040 i) ec11169_2319_1_1317 (nat_lit 65536) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_734 (ec11169_2319_1_2040 i) (ec11169_2319_1_2469 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2765 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2638 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1249 ec11169_2319_1_1011 (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_639 (ec11169_2319_1_2005 i) (ec11169_2319_1_2435 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2790 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2882 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_3010 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.mul (Nat.succ (nat_lit 2559)) ec11169_2319_1_1700) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2601 sa C i m ec11169_2319_1_1700 Bool.false (nat_lit 2559) (ec11169_2319_1_3005 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3011 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1321 ec11169_2319_1_1505) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3009 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2046 i (ec11169_2319_1_2425 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_3013 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1702 ec11169_2319_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1702 ec11169_2319_1_1633 Bool.false Bool.false (ec11169_2319_1_3010 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3016 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec11169_2319_1_1747) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1747 Bool.true (nat_lit 343597383679) (ec11169_2319_1_3011 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3017 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_214 ec11169_2319_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1063 ec11169_2319_1_1155) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_1063 ec11169_2319_1_1155 (ec11169_2319_1_2664 K ec_h0 ec_h1 Q sa C i m (nat_lit 100000) (ec11169_2319_1_2890 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_322 ec11169_2319_1_214 (ec11169_2319_1_2237 sa C i m) (ec11169_2319_1_2877 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_3018 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1063 ec11169_2319_1_1155) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3017 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_656

private theorem ec11169_2319_1_3019 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1722 ec11169_2319_1_1677) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1722 ec11169_2319_1_1677 Bool.false Bool.false (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1720 Bool.false (nat_lit 1048575) (ec11169_2319_1_2675 sa C i m (ec11169_2319_1_2036 C m) (ec11169_2319_1_2027 C m) ec11169_2319_1_1409 ec11169_2319_1_1433 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_838 (ec11169_2319_1_2036 C m) (ec11169_2319_1_2542 sa C i m) (ec11169_2319_1_2756 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_887 (ec11169_2319_1_2027 C m) (ec11169_2319_1_2583 sa C i m) (ec11169_2319_1_2744 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2002 C m) (ec11169_2319_1_1999 C m) (ec11169_2319_1_2006 C m)))) (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1670 Bool.false (nat_lit 4194303) (ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1448 ec11169_2319_1_1186 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_945 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2644 sa C i m) (ec11169_2319_1_2704 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_434 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2325 C m) (ec11169_2319_1_2883 sa C i m)) (ec11169_2319_1_2461 sa i)))

private theorem ec11169_2319_1_3021 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1498 ec11169_2319_1_1439) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2991 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_924 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2626 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2702 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_3023 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1581 ec11169_2319_1_1574) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1581 ec11169_2319_1_1574 Bool.false Bool.true (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1572 Bool.false (nat_lit 511) (ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_976 ec11169_2319_1_1387 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_41 (ec11169_2319_1_2062 sa i) ec11169_2319_1_377 (ec11169_2319_1_2856 sa C i m)) (ec11169_2319_1_2697 sa C i m) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1565 Bool.true (nat_lit 33554431) (ec11169_2319_1_2617 sa C i m ec11169_2319_1_591 (ec11169_2319_1_2040 i) ec11169_2319_1_1190 ec11169_2319_1_1259 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_549 ec11169_2319_1_591 (ec11169_2319_1_2382 sa C i m) (ec11169_2319_1_2801 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_676 (ec11169_2319_1_2040 i) (ec11169_2319_1_2443 sa C i m) (ec11169_2319_1_2771 sa C i m)) (ec11169_2319_1_2077 i (ec11169_2319_1_2035 i (ec11169_2319_1_2208 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))))

private theorem ec11169_2319_1_3024 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 360287970188591103)) ec11169_2319_1_1487) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1487 Bool.false (nat_lit 360287970188591103) (ec11169_2319_1_3018 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3026 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1477 ec11169_2319_1_1675) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1477 ec11169_2319_1_1675 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1463 Bool.false (nat_lit 175921860444159) (ec11169_2319_1_2595 sa C i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_996 ec11169_2319_1_1140 (ec11169_2319_1_2605 sa C i m (nat_lit 100000) (ec11169_2319_1_2859 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_413 ec11169_2319_1_214 (ec11169_2319_1_2324 sa i) (ec11169_2319_1_2817 sa C i m)) ec11169_2319_1_656)) (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1664 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_2591 sa C i m) (ec11169_2319_1_2012 C m) (ec11169_2319_1_2013 C m) ec11169_2319_1_1331 ec11169_2319_1_1342 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_804 (ec11169_2319_1_2012 C m) (ec11169_2319_1_2484 sa C i m) (ec11169_2319_1_2729 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_831 (ec11169_2319_1_2013 C m) (ec11169_2319_1_2497 sa C i m) (ec11169_2319_1_2720 sa C i m)) (ec11169_2319_1_1966 m C).2.2.1))

private theorem ec11169_2319_1_3027 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1460 ec11169_2319_1_1355) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2971 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_823 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2522 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2734 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_3031 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1498 ec11169_2319_1_1439) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3021 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2688 C m)

private theorem ec11169_2319_1_3032 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1864 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1792 ec11169_2319_1_1864) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1792 ec11169_2319_1_1864 Bool.false Bool.false (ec11169_2319_1_3026 sa C i m)

private theorem ec11169_2319_1_3035 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1540 ec11169_2319_1_1634) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1540 ec11169_2319_1_1634 Bool.false Bool.false (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1523 Bool.false (nat_lit 2559) (ec11169_2319_1_2620 sa C i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1100 ec11169_2319_1_1274 (ec11169_2319_1_2838 sa C i m) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_693 ec11169_2319_1_66 (ec11169_2319_1_2464 sa C i m) (ec11169_2319_1_2761 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1620 Bool.false (nat_lit 511) (ec11169_2319_1_2620 sa C i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1256 ec11169_2319_1_1297 (ec11169_2319_1_2616 sa C i m ec11169_2319_1_64 ec11169_2319_1_1243 (nat_lit 5) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_629 ec11169_2319_1_64 (ec11169_2319_1_2426 sa C i m) (ec11169_2319_1_2778 sa C i m))) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_723 ec11169_2319_1_62 (ec11169_2319_1_2470 sa C i m) (ec11169_2319_1_2751 sa C i m)) ec11169_2319_1_234))

private theorem ec11169_2319_1_3036 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1460 ec11169_2319_1_1355) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3027 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2688 C m)

private theorem ec11169_2319_1_3038 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 1048575)) ec11169_2319_1_1755) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1755 Bool.false (nat_lit 1048575) (ec11169_2319_1_3031 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3040 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 68719476735)) ec11169_2319_1_1727) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1727 Bool.false (nat_lit 68719476735) (ec11169_2319_1_3036 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3042 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1673 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1757 ec11169_2319_1_1673) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1757 ec11169_2319_1_1673 Bool.false Bool.false (ec11169_2319_1_3038 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3043 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT ec11169_2319_1_222 ec11169_2319_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1051 ec11169_2319_1_1101) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2660 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_1051 ec11169_2319_1_1101 (ec11169_2319_1_2664 K ec_h0 ec_h1 Q sa C i m (nat_lit 69) (ec11169_2319_1_2890 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2654 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_1048 (nat_lit 100) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_2 ec11169_2319_1_615 ec11169_2319_1_446 (ec11169_2319_1_2886 K ec_h0 ec_h1 Q sa C i m)))

private theorem ec11169_2319_1_3044 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1051 ec11169_2319_1_1101) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3043 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec11169_2319_1_3045 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1736 ec11169_2319_1_1626) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1736 ec11169_2319_1_1626 Bool.false Bool.false (ec11169_2319_1_3040 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3046 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1589 ec11169_2319_1_1539) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1589 ec11169_2319_1_1539 Bool.false Bool.false (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1577 Bool.false (nat_lit 127) (ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2071 C m) (ec11169_2319_1_2111 C m) ec11169_2319_1_1182 ec11169_2319_1_1318 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_528 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2361 sa C i m) (ec11169_2319_1_2807 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_784 (ec11169_2319_1_2111 C m) (ec11169_2319_1_2478 sa C i m) (ec11169_2319_1_2743 sa C i m)) (ec11169_2319_1_2283 C m))) (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1526 Bool.false (nat_lit 511) (ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1322 ec11169_2319_1_971 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_808 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2501 sa C i m) (ec11169_2319_1_2733 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_41 (ec11169_2319_1_2062 sa i) ec11169_2319_1_377 (ec11169_2319_1_2856 sa C i m)) (ec11169_2319_1_2461 sa i)))

private theorem ec11169_2319_1_3049 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 870399)) ec11169_2319_1_1471) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1471 Bool.true (nat_lit 870399) (ec11169_2319_1_3044 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3051 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1481 ec11169_2319_1_1712) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2975 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1704 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1380 ec11169_2319_1_1428 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_851 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2533 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2722 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_927 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2593 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2628 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2461 sa i)))

private theorem ec11169_2319_1_3053 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real ec11169_2319_1_214 ec11169_2319_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1145 ec11169_2319_1_1169) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2679 sa C i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_1145 ec11169_2319_1_1169 (ec11169_2319_1_2683 sa C i m (nat_lit 100000) (ec11169_2319_1_2897 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_270 ec11169_2319_1_214 (ec11169_2319_1_2286 C m) (ec11169_2319_1_2885 sa C i m))

private theorem ec11169_2319_1_3054 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1145 ec11169_2319_1_1169) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3053 sa C i m ec11169_2319_1_656

private theorem ec11169_2319_1_3056 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 288230376150663167)) ec11169_2319_1_1497) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1497 Bool.false (nat_lit 288230376150663167) (ec11169_2319_1_3054 sa C i m)

private theorem ec11169_2319_1_3057 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1616 ec11169_2319_1_1698) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1616 ec11169_2319_1_1698 Bool.false Bool.false (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1597 Bool.false (nat_lit 5242879) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1394 ec11169_2319_1_1099 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_842 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2541 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2740 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_72 (ec11169_2319_1_2062 sa i) ec11169_2319_1_852 (ec11169_2319_1_2884 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2461 sa i))) (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1693 Bool.false (nat_lit 1048575) (ec11169_2319_1_2659 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2113 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec11169_2319_1_2071 C m)) ec11169_2319_1_1358 ec11169_2319_1_1374 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_807 (ec11169_2319_1_2113 C m) (ec11169_2319_1_2495 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2764 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_830 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2531 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2752 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2078 C m).1))

private theorem ec11169_2319_1_3058 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT ec11169_2319_1_222 ec11169_2319_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1139 ec11169_2319_1_1174) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2673 sa C i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_1139 ec11169_2319_1_1174 (ec11169_2319_1_2683 sa C i m (nat_lit 69) (ec11169_2319_1_2897 sa C i m)) (ec11169_2319_1_2677 sa C i m ec11169_2319_1_615 ec11169_2319_1_1151 (nat_lit 100) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_148 ec11169_2319_1_615 (ec11169_2319_1_2252 C m) (ec11169_2319_1_2889 sa C i m)))

private theorem ec11169_2319_1_3059 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1139 ec11169_2319_1_1174) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3058 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec11169_2319_1_3060 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2030 C m) (ec11169_2319_1_2014 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1136 ec11169_2319_1_1067) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1136 ec11169_2319_1_1067 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_80 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2161 C m) (ec11169_2319_1_2892 sa C i m)) (ec11169_2319_1_2667 sa C i m (nat_lit 1) (ec11169_2319_1_2030 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115293303383969707753472)) (ec11169_2319_1_2895 sa C i m))

private theorem ec11169_2319_1_3061 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1136 ec11169_2319_1_1067) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3060 sa C i m (ec11169_2319_1_2043 C m)

private theorem ec11169_2319_1_3062 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 696319)) ec11169_2319_1_1496) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1496 Bool.true (nat_lit 696319) (ec11169_2319_1_3059 sa C i m)

private theorem ec11169_2319_1_3063 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 1048575)) ec11169_2319_1_1480) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1480 Bool.false (nat_lit 1048575) (ec11169_2319_1_3061 sa C i m)

private theorem ec11169_2319_1_3064 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1558 ec11169_2319_1_1546) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1558 ec11169_2319_1_1546 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1537 Bool.false (nat_lit 49) (ec11169_2319_1_2602 sa C i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1138 ec11169_2319_1_1271 (ec11169_2319_1_2598 sa C i m ec11169_2319_1_615 ec11169_2319_1_1107 (nat_lit 594) (ec11169_2319_1_2827 sa C i m)) (ec11169_2319_1_2600 sa C i m ec11169_2319_1_64 ec11169_2319_1_1252 (nat_lit 256) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_660 ec11169_2319_1_64 (ec11169_2319_1_2445 sa C i m) (ec11169_2319_1_2767 sa C i m))) ec11169_2319_1_457)) (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1527 Bool.false (nat_lit 12799) (ec11169_2319_1_2595 sa C i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1107 ec11169_2319_1_1277 (ec11169_2319_1_2827 sa C i m) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_696 ec11169_2319_1_66 (ec11169_2319_1_2453 sa C i m) (ec11169_2319_1_2759 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

private theorem ec11169_2319_1_3065 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1823 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1488 ec11169_2319_1_1823) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1488 ec11169_2319_1_1823 Bool.false Bool.false (ec11169_2319_1_3063 sa C i m)

private theorem ec11169_2319_1_3066 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1562 ec11169_2319_1_1082) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1562 ec11169_2319_1_1082 Bool.false Bool.true (ec11169_2319_1_2635 K ec_h0 ec_h1 Q sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_1992 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) ec11169_2319_1_1229 ec11169_2319_1_1222 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) ec11169_2319_1_1206 (nat_lit 1048576) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_556 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2381 C m) (ec11169_2319_1_2814 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2815 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_1965 K ec_h0 ec_h1 Q (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_718 K ec_h0 ec_h1 Q ec11169_2319_1_355 (ec11169_2319_1_1968 K ec_h0 ec_h1 Q) (ec11169_2319_1_1994 K ec_h0 ec_h1 Q))).1) (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1025 Bool.true (nat_lit 2361183241074537368224006143) (ec11169_2319_1_2636 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_987 (ec11169_2319_1_2634 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2879 K ec_h0 ec_h1 Q sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec11169_2319_1_3067 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1844 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1730 ec11169_2319_1_1844) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1730 ec11169_2319_1_1844 Bool.true Bool.true (ec11169_2319_1_3066 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3068 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1108 ec11169_2319_1_1613) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1108 ec11169_2319_1_1613 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1068 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2635 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2045 C m) (nat_lit 0) ec11169_2319_1_1012 (ec11169_2319_1_2634 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_42 (ec11169_2319_1_2045 C m) ec11169_2319_1_359 (ec11169_2319_1_2874 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2109 C m (ec11169_2319_1_2034 m (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_2685 sa i (ec11169_2319_1_2693 sa i (ec11169_2319_1_2255 sa i (ec11169_2319_1_2524 sa i (ec11169_2319_1_2425 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (ec11169_2319_1_2692 sa i (ec11169_2319_1_2450 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1))) (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1592 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2635 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2030 C m) (ec11169_2319_1_2071 C m) ec11169_2319_1_1345 ec11169_2319_1_1170 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_805 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2494 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2746 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_486 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2335 C m) (ec11169_2319_1_2831 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2222 C m (ec11169_2319_1_2039 C m (ec11169_2319_1_2118 sa i m (ec11169_2319_1_2140 sa i (ec11169_2319_1_2145 sa i (ec11169_2319_1_2407 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (ec11169_2319_1_2210 sa i)) (ec11169_2319_1_2285 sa i)) (ec11169_2319_1_2254 sa i m a))))))

private theorem ec11169_2319_1_3069 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1188 ec11169_2319_1_1491) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2636 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) ec11169_2319_1_1188 ec11169_2319_1_1491 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2071 C m) ec11169_2319_1_1175 (nat_lit 65536) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_486 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2335 C m) (ec11169_2319_1_2831 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2926 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3070 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1188 ec11169_2319_1_1491) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3069 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2181 C m)

private theorem ec11169_2319_1_3071 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 1048575)) ec11169_2319_1_1703) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1703 Bool.true (nat_lit 1048575) (ec11169_2319_1_3070 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3072 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1659 ec11169_2319_1_1532) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1659 ec11169_2319_1_1532 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1653 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1284 ec11169_2319_1_1333 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_64 ec11169_2319_1_1268 (nat_lit 5) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_667 ec11169_2319_1_64 (ec11169_2319_1_2454 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2783 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_768 ec11169_2319_1_62 (ec11169_2319_1_2488 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2754 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_234)) (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1518 Bool.false (nat_lit 22517998136852478) (ec11169_2319_1_2635 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_353 (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) ec11169_2319_1_1163 ec11169_2319_1_1222 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_214 ec11169_2319_1_1137 (nat_lit 1048576) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_341 ec11169_2319_1_214 (ec11169_2319_1_2258 C m) (ec11169_2319_1_2848 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2815 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_1965 K ec_h0 ec_h1 Q ec11169_2319_1_214 (ec11169_2319_1_720 K ec_h0 ec_h1 Q ec11169_2319_1_355 (ec11169_2319_1_1968 K ec_h0 ec_h1 Q) (ec11169_2319_1_1994 K ec_h0 ec_h1 Q))).1))

private theorem ec11169_2319_1_3073 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1751 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1716 ec11169_2319_1_1751) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1716 ec11169_2319_1_1751 Bool.true Bool.true (ec11169_2319_1_3071 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3074 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1291 ec11169_2319_1_1511) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2660 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1291 ec11169_2319_1_1511 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2040 i) ec11169_2319_1_1273 (nat_lit 65536) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_625 (ec11169_2319_1_2040 i) (ec11169_2319_1_2452 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2811 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2972 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3076 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1291 ec11169_2319_1_1511) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3074 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2046 i (ec11169_2319_1_2421 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_3077 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 5242879)) ec11169_2319_1_1743) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1743 Bool.true (nat_lit 5242879) (ec11169_2319_1_3076 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3078 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1531 ec11169_2319_1_1762) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1531 ec11169_2319_1_1762 Bool.false Bool.false (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1513 Bool.false (nat_lit 511) (ec11169_2319_1_2620 sa C i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1225 ec11169_2319_1_1149 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_599 ec11169_2319_1_65 (ec11169_2319_1_2411 sa C i m) (ec11169_2319_1_2785 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_473 ec11169_2319_1_354 (ec11169_2319_1_2349 sa C i m) (ec11169_2319_1_2816 sa C i m)) ec11169_2319_1_582)) (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1759 Bool.false (nat_lit 511) (ec11169_2319_1_2620 sa C i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1638 ec11169_2319_1_1216 (ec11169_2319_1_2618 sa C i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1282 ec11169_2319_1_1286 (ec11169_2319_1_2616 sa C i m ec11169_2319_1_66 ec11169_2319_1_1275 (nat_lit 5) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_693 ec11169_2319_1_66 (ec11169_2319_1_2464 sa C i m) (ec11169_2319_1_2761 sa C i m))) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_723 ec11169_2319_1_62 (ec11169_2319_1_2470 sa C i m) (ec11169_2319_1_2751 sa C i m))) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_599 ec11169_2319_1_65 (ec11169_2319_1_2411 sa C i m) (ec11169_2319_1_2785 sa C i m)) ec11169_2319_1_450))

private theorem ec11169_2319_1_3079 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1519 ec11169_2319_1_1495) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1519 ec11169_2319_1_1495 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1509 Bool.false (nat_lit 167772159) (ec11169_2319_1_2602 sa C i m ec11169_2319_1_353 ec11169_2319_1_591 ec11169_2319_1_1167 ec11169_2319_1_1211 (ec11169_2319_1_2598 sa C i m ec11169_2319_1_214 ec11169_2319_1_1133 (nat_lit 1048576) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_413 ec11169_2319_1_214 (ec11169_2319_1_2324 sa i) (ec11169_2319_1_2817 sa C i m))) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_583 ec11169_2319_1_591 (ec11169_2319_1_2393 sa C i m) (ec11169_2319_1_2787 sa C i m)) ec11169_2319_1_1418)) (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1492 Bool.false (nat_lit 2559) (ec11169_2319_1_2602 sa C i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1183 ec11169_2319_1_1061 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_533 ec11169_2319_1_354 (ec11169_2319_1_2364 sa i m) (ec11169_2319_1_2803 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_166 (ec11169_2319_1_150 sa) (ec11169_2319_1_2238 sa i) (ec11169_2319_1_2828 sa C i m)) (ec11169_2319_1_1892 sa)))

private theorem ec11169_2319_1_3081 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1822 ec11169_2319_1_1838) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1822 ec11169_2319_1_1838 Bool.false Bool.false (ec11169_2319_1_3078 sa C i m)

private theorem ec11169_2319_1_3083 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1337 ec11169_2319_1_1552) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2673 sa C i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1337 ec11169_2319_1_1552 (ec11169_2319_1_2676 sa C i m (ec11169_2319_1_2040 i) ec11169_2319_1_1308 (nat_lit 65536) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_673 (ec11169_2319_1_2040 i) (ec11169_2319_1_2477 sa C i m) (ec11169_2319_1_2818 sa C i m))) (ec11169_2319_1_2996 sa C i m)

private theorem ec11169_2319_1_3084 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1337 ec11169_2319_1_1552) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3083 sa C i m (ec11169_2319_1_2046 i (ec11169_2319_1_2372 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_3085 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 4194303)) ec11169_2319_1_1754) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1754 Bool.true (nat_lit 4194303) (ec11169_2319_1_3084 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3086 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1738 ec11169_2319_1_1615) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2974 sa C i m (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1593 Bool.false (nat_lit 127) (ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1405 ec11169_2319_1_1070 (ec11169_2319_1_2616 sa C i m (ec11169_2319_1_2004 m) ec11169_2319_1_1390 (nat_lit 5) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_895 (ec11169_2319_1_2004 m) (ec11169_2319_1_2585 sa C i m) (ec11169_2319_1_2612 sa C i m))) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_195 (ec11169_2319_1_2026 m) (ec11169_2319_1_2241 sa C i m) (ec11169_2319_1_2837 sa C i m)) (ec11169_2319_1_2518 m)))

private theorem ec11169_2319_1_3087 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1756 ec11169_2319_1_1796) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1756 ec11169_2319_1_1796 Bool.true Bool.false (ec11169_2319_1_3085 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3090 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1702 ec11169_2319_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3013 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1617 Bool.false (nat_lit 511) (ec11169_2319_1_2602 sa C i m (ec11169_2319_1_2030 C m) (ec11169_2319_1_2071 C m) ec11169_2319_1_1354 ec11169_2319_1_1196 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_853 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2526 sa C i m) (ec11169_2319_1_2709 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_550 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2368 sa i m) (ec11169_2319_1_2796 sa C i m)) (ec11169_2319_1_2222 C m (ec11169_2319_1_2643 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a))))

private theorem ec11169_2319_1_3093 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1599 ec11169_2319_1_1737) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1599 ec11169_2319_1_1737 Bool.false Bool.true (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1582 Bool.false (nat_lit 511) (ec11169_2319_1_2613 sa C i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1165 ec11169_2319_1_1346 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_473 ec11169_2319_1_354 (ec11169_2319_1_2349 sa C i m) (ec11169_2319_1_2816 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_818 (ec11169_2319_1_150 sa) (ec11169_2319_1_2529 sa C i m) (ec11169_2319_1_2721 sa C i m)) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3006 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3094 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1678 ec11169_2319_1_1541) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1678 ec11169_2319_1_1541 Bool.false Bool.false (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1669 Bool.false (nat_lit 5242879) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1330 ec11169_2319_1_1347 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_64 ec11169_2319_1_1313 (nat_lit 5) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_707 ec11169_2319_1_64 (ec11169_2319_1_2480 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2791 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_772 ec11169_2319_1_62 (ec11169_2319_1_2489 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2776 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_234)) (ec11169_2319_1_2968 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3098 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1770 ec11169_2319_1_1569) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1770 ec11169_2319_1_1569 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1764 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1656 ec11169_2319_1_1238 (ec11169_2319_1_2632 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1315 ec11169_2319_1_1323 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_66 ec11169_2319_1_1285 (nat_lit 5) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_699 ec11169_2319_1_66 (ec11169_2319_1_2463 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2775 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_768 ec11169_2319_1_62 (ec11169_2319_1_2488 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2754 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_606 ec11169_2319_1_65 (ec11169_2319_1_2414 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2798 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_450)) (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1554 Bool.false (nat_lit 6710886399) (ec11169_2319_1_2635 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1120 ec11169_2319_1_1288 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_1093 (nat_lit 594) (ec11169_2319_1_2869 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2633 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_64 ec11169_2319_1_1272 (nat_lit 256) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_667 ec11169_2319_1_64 (ec11169_2319_1_2454 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2783 K ec_h0 ec_h1 Q sa C i m))) ec11169_2319_1_457))

private theorem ec11169_2319_1_3099 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1551 ec11169_2319_1_1146) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2995 sa C i m (ec11169_2319_1_2667 sa C i m ec11169_2319_1_80 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2161 C m) (ec11169_2319_1_2892 sa C i m))

private theorem ec11169_2319_1_3100 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1551 ec11169_2319_1_1146) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3099 sa C i m (ec11169_2319_1_2329 C m (ec11169_2319_1_2163 C m (ec11169_2319_1_2049 C m) (ec11169_2319_1_2179 C m (ec11169_2319_1_2049 C m) (ec11169_2319_1_2016 m) (ec11169_2319_1_555 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec11169_2319_1_2004 m) ec11169_2319_1_127 (ec11169_2319_1_743 C) (ec11169_2319_1_743 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec11169_2319_1_743 C)))) (ec11169_2319_1_2178 C m (ec11169_2319_1_2049 C m) (ec11169_2319_1_555 C) (ec11169_2319_1_2016 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec11169_2319_1_2004 m) (ec11169_2319_1_743 C) ec11169_2319_1_127 (ec11169_2319_1_743 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec11169_2319_1_743 C))))) (ec11169_2319_1_2357 C m) (ec11169_2319_1_171 C))

private theorem ec11169_2319_1_3101 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1456 ec11169_2319_1_1836) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2912 sa C i m (ec11169_2319_1_2596 sa C i m ec11169_2319_1_1696 ec11169_2319_1_1768 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1689 Bool.false (nat_lit 511) (ec11169_2319_1_2595 sa C i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1383 ec11169_2319_1_1365 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_880 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2539 sa C i m) (ec11169_2319_1_2696 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_853 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2526 sa C i m) (ec11169_2319_1_2709 sa C i m)) (ec11169_2319_1_2043 C m))) (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1765 Bool.false (nat_lit 511) (ec11169_2319_1_2595 sa C i m (ec11169_2319_1_2150 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1586 ec11169_2319_1_1375 (ec11169_2319_1_2599 sa C i m (ec11169_2319_1_2013 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1349 ec11169_2319_1_1156 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_831 (ec11169_2319_1_2013 C m) (ec11169_2319_1_2497 sa C i m) (ec11169_2319_1_2720 sa C i m)) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_462 (ec11169_2319_1_2026 m) (ec11169_2319_1_2338 sa i) (ec11169_2319_1_2810 sa C i m))) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_880 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2539 sa C i m) (ec11169_2319_1_2696 sa C i m)) (ec11169_2319_1_2168 C m (ec11169_2319_1_2150 C m) (ec11169_2319_1_2604 C m) (ec11169_2319_1_2067 C m (ec11169_2319_1_2013 C m) (ec11169_2319_1_2026 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2319_1_2045 C m) (ec11169_2319_1_2013 C m) (ec11169_2319_1_2073 C m) (ec11169_2319_1_2011 m (ec11169_2319_1_67 C) (ec11169_2319_1_2028 m) (ec11169_2319_1_558 C) (ec11169_2319_1_2073 C m) (ec11169_2319_1_2016 m) (ec11169_2319_1_98 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec11169_2319_1_67 C) (ec11169_2319_1_2028 m) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2051 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2319_1_67 C) (ec11169_2319_1_2004 m) (ec11169_2319_1_558 C) (ec11169_2319_1_2028 m) (ec11169_2319_1_2073 C m) (ec11169_2319_1_98 C) (ec11169_2319_1_2016 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec11169_2319_1_67 C) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2028 m) (ec11169_2319_1_2060 m)))) (ec11169_2319_1_2052 m)) (ec11169_2319_1_171 C)))))

private theorem ec11169_2319_1_3102 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ (nat_lit 1048575)) ec11169_2319_1_1732) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m ec11169_2319_1_1732 Bool.false (nat_lit 1048575) (ec11169_2319_1_3100 sa C i m)

private theorem ec11169_2319_1_3104 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1687 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1739 ec11169_2319_1_1687) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1739 ec11169_2319_1_1687 Bool.false Bool.false (ec11169_2319_1_3102 sa C i m)

private theorem ec11169_2319_1_3105 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1695 ec11169_2319_1_1817) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1695 ec11169_2319_1_1817 Bool.false Bool.false (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1691 Bool.false (nat_lit 127) (ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1376 ec11169_2319_1_1361 (ec11169_2319_1_2609 sa C i m ec11169_2319_1_882 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2544 sa C i m) (ec11169_2319_1_2698 sa C i m)) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_843 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2535 sa C i m) (ec11169_2319_1_2711 sa C i m)) (ec11169_2319_1_2043 C m))) (ec11169_2319_1_3086 sa C i m)

private theorem ec11169_2319_1_3106 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1697 ec11169_2319_1_1576) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1697 ec11169_2319_1_1576 Bool.false Bool.false (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1692 Bool.false (nat_lit 4194303) (ec11169_2319_1_2679 sa C i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1362 ec11169_2319_1_1373 (ec11169_2319_1_2676 sa C i m ec11169_2319_1_64 ec11169_2319_1_1351 (nat_lit 5) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_739 ec11169_2319_1_64 (ec11169_2319_1_2498 sa C i m) (ec11169_2319_1_2797 sa C i m))) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_806 ec11169_2319_1_62 (ec11169_2319_1_2523 sa C i m) (ec11169_2319_1_2779 sa C i m)) ec11169_2319_1_234)) (ec11169_2319_1_2999 sa C i m)

private theorem ec11169_2319_1_3107 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1757 ec11169_2319_1_1673) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3042 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1660 Bool.false (nat_lit 1048575) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1451 ec11169_2319_1_1171 (ec11169_2319_1_2656 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2004 m) ec11169_2319_1_1446 (nat_lit 5) (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_947 (ec11169_2319_1_2004 m) (ec11169_2319_1_2645 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2652 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_365 (ec11169_2319_1_2026 m) (ec11169_2319_1_2268 sa C i m) (ec11169_2319_1_2873 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2518 m)))

private theorem ec11169_2319_1_3109 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1736 ec11169_2319_1_1626) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3045 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1608 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1429 ec11169_2319_1_1071 (ec11169_2319_1_2639 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2004 m) ec11169_2319_1_1408 (nat_lit 5) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_899 (ec11169_2319_1_2004 m) (ec11169_2319_1_2565 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2699 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_81 (ec11169_2319_1_2026 m) (ec11169_2319_1_2122 C m) (ec11169_2319_1_2868 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2518 m)))

private theorem ec11169_2319_1_3110 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1625 ec11169_2319_1_1807) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1625 ec11169_2319_1_1807 Bool.true Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1610 Bool.true (nat_lit 22517998136852479) (ec11169_2319_1_2636 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) (ec11169_2319_1_2040 i) ec11169_2319_1_1220 ec11169_2319_1_1312 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_595 (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) (ec11169_2319_1_2400 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2805 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_734 (ec11169_2319_1_2040 i) (ec11169_2319_1_2469 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2765 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1980 K ec_h0 ec_h1 Q (nat_lit 0) (ec11169_2319_1_2040 i) (ec11169_2319_1_1995 K ec_h0 ec_h1 Q (nat_lit 0) (ec11169_2319_1_2005 i) (ec11169_2319_1_2347 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_3051 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3111 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1676 ec11169_2319_1_1821) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1676 ec11169_2319_1_1821 Bool.false Bool.false (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1665 Bool.false (nat_lit 1048575) (ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2071 C m) (ec11169_2319_1_2111 C m) ec11169_2319_1_1270 ec11169_2319_1_1388 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_602 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2428 sa C i m) (ec11169_2319_1_2843 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_824 (ec11169_2319_1_2111 C m) (ec11169_2319_1_2528 sa C i m) (ec11169_2319_1_2768 sa C i m)) (ec11169_2319_1_2283 C m))) (ec11169_2319_1_3019 sa C i m)

private theorem ec11169_2319_1_3112 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1849 ec11169_2319_1_1865) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1849 ec11169_2319_1_1865 Bool.true Bool.false (ec11169_2319_1_3110 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3113 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1110 ec11169_2319_1_1485) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1110 ec11169_2319_1_1485 Bool.true Bool.true (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1053 Bool.true (nat_lit 36028797013361612318719) (ec11169_2319_1_2660 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_1007 (ec11169_2319_1_2662 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2891 K ec_h0 ec_h1 Q sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec11169_2319_1_3049 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3115 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1868 ec11169_2319_1_1854) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1868 ec11169_2319_1_1854 Bool.false Bool.false (ec11169_2319_1_3111 sa C i m)

private theorem ec11169_2319_1_3117 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1776 ec11169_2319_1_1573) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2950 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2943 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3118 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1544 ec11169_2319_1_1800) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1544 ec11169_2319_1_1800 Bool.false Bool.false (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1525 Bool.false (nat_lit 9) (ec11169_2319_1_2613 sa C i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1143 ec11169_2319_1_1264 (ec11169_2319_1_2616 sa C i m ec11169_2319_1_615 ec11169_2319_1_1100 (nat_lit 594) (ec11169_2319_1_2838 sa C i m)) (ec11169_2319_1_2614 sa C i m ec11169_2319_1_64 ec11169_2319_1_1244 (nat_lit 256) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_629 ec11169_2319_1_64 (ec11169_2319_1_2426 sa C i m) (ec11169_2319_1_2778 sa C i m))) ec11169_2319_1_457)) (ec11169_2319_1_3035 sa C i m)

private theorem ec11169_2319_1_3119 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1648 ec11169_2319_1_1778) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1648 ec11169_2319_1_1778 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1640 Bool.false (nat_lit 2559) (ec11169_2319_1_2595 sa C i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1278 ec11169_2319_1_1306 (ec11169_2319_1_2598 sa C i m ec11169_2319_1_64 ec11169_2319_1_1255 (nat_lit 5) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_660 ec11169_2319_1_64 (ec11169_2319_1_2445 sa C i m) (ec11169_2319_1_2767 sa C i m))) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_780 ec11169_2319_1_62 (ec11169_2319_1_2479 sa C i m) (ec11169_2319_1_2739 sa C i m)) ec11169_2319_1_234)) (ec11169_2319_1_3079 sa C i m)

private theorem ec11169_2319_1_3120 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1478 ec11169_2319_1_1803) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2913 sa C i m (ec11169_2319_1_2980 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3121 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1870 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1835 ec11169_2319_1_1870) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1835 ec11169_2319_1_1870 Bool.false Bool.true (ec11169_2319_1_3119 sa C i m)

private theorem ec11169_2319_1_3122 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1781 ec11169_2319_1_1745) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1781 ec11169_2319_1_1745 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1779 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_1662 ec11169_2319_1_1377 (ec11169_2319_1_2632 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1389 ec11169_2319_1_1262 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_891 (ec11169_2319_1_150 sa) (ec11169_2319_1_2543 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2712 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_639 (ec11169_2319_1_2005 i) (ec11169_2319_1_2435 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2790 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_851 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2533 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2722 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2450 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_3068 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3123 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1654 ec11169_2319_1_1813) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1654 ec11169_2319_1_1813 Bool.false Bool.false (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1646 Bool.false (nat_lit 1048575) (ec11169_2319_1_2659 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2136 C m) (ec11169_2319_1_2113 C m) ec11169_2319_1_1240 ec11169_2319_1_1368 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_585 (ec11169_2319_1_2136 C m) (ec11169_2319_1_2379 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2832 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_807 (ec11169_2319_1_2113 C m) (ec11169_2319_1_2495 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2764 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2121 C m) (ec11169_2319_1_2085 C m) (ec11169_2319_1_2352 C m)))) (ec11169_2319_1_3057 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3125 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1855 ec11169_2319_1_1875) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1855 ec11169_2319_1_1875 Bool.false Bool.false (ec11169_2319_1_3123 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3126 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1168 ec11169_2319_1_1504) (Bool.or Bool.true Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1168 ec11169_2319_1_1504 Bool.true Bool.true (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1141 Bool.true (nat_lit 28823037610668318334975) (ec11169_2319_1_2682 sa C i m ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_1096 (ec11169_2319_1_2672 sa C i m) (ec11169_2319_1_2896 sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec11169_2319_1_3062 sa C i m)

private theorem ec11169_2319_1_3127 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1602 ec11169_2319_1_1493) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1602 ec11169_2319_1_1493 Bool.true Bool.false (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1584 Bool.true (nat_lit 343597383679) (ec11169_2319_1_2660 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) (ec11169_2319_1_2040 i) ec11169_2319_1_1226 ec11169_2319_1_1279 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_547 (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) (ec11169_2319_1_2366 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2844 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_625 (ec11169_2319_1_2040 i) (ec11169_2319_1_2452 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2811 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1971 K ec_h0 ec_h1 Q (nat_lit 0) (ec11169_2319_1_2040 i) (ec11169_2319_1_1997 K ec_h0 ec_h1 Q (nat_lit 0) (ec11169_2319_1_2005 i) (ec11169_2319_1_2344 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_3024 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3128 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1789 ec11169_2319_1_1624) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2978 sa C i m (ec11169_2319_1_2965 sa C i m)

private theorem ec11169_2319_1_3129 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1763 ec11169_2319_1_1791) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1763 ec11169_2319_1_1791 Bool.false Bool.false (ec11169_2319_1_2601 sa C i m ec11169_2319_1_1760 Bool.false (nat_lit 2559) (ec11169_2319_1_2595 sa C i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1645 ec11169_2319_1_1218 (ec11169_2319_1_2599 sa C i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1303 ec11169_2319_1_1316 (ec11169_2319_1_2598 sa C i m ec11169_2319_1_66 ec11169_2319_1_1276 (nat_lit 5) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_696 ec11169_2319_1_66 (ec11169_2319_1_2453 sa C i m) (ec11169_2319_1_2759 sa C i m))) (ec11169_2319_1_2588 sa C i m ec11169_2319_1_780 ec11169_2319_1_62 (ec11169_2319_1_2479 sa C i m) (ec11169_2319_1_2739 sa C i m))) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_601 ec11169_2319_1_65 (ec11169_2319_1_2403 sa C i m) (ec11169_2319_1_2781 sa C i m)) ec11169_2319_1_450)) (ec11169_2319_1_3064 sa C i m)

private theorem ec11169_2319_1_3130 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1729 ec11169_2319_1_1828) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1729 ec11169_2319_1_1828 Bool.false Bool.false (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1725 Bool.false (nat_lit 1048575) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1435 ec11169_2319_1_1430 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_924 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2626 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2702 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_904 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2603 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2715 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2043 C m))) (ec11169_2319_1_3107 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3132 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1479 ec11169_2319_1_1797) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2939 sa C i m (ec11169_2319_1_3023 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3134 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1476 ec11169_2319_1_1795) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2922 sa C i m (ec11169_2319_1_3046 sa C i m)

private theorem ec11169_2319_1_3135 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1830 ec11169_2319_1_1867) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1830 ec11169_2319_1_1867 Bool.false Bool.false (ec11169_2319_1_3134 sa C i m)

private theorem ec11169_2319_1_3136 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1756 ec11169_2319_1_1796) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3087 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1794 Bool.false (nat_lit 4194303) (ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_1701 ec11169_2319_1_1450 (ec11169_2319_1_2671 sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1454 ec11169_2319_1_1283 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_988 (ec11169_2319_1_150 sa) (ec11169_2319_1_2647 sa C i m) (ec11169_2319_1_2668 sa C i m)) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_645 (ec11169_2319_1_2005 i) (ec11169_2319_1_2462 sa C i m) (ec11169_2319_1_2829 sa C i m))) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_945 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2644 sa C i m) (ec11169_2319_1_2704 sa C i m)) (ec11169_2319_1_2387 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_3138 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1556 ec11169_2319_1_1805) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1556 ec11169_2319_1_1805 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1536 Bool.false (nat_lit 1717986918399) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1093 ec11169_2319_1_1300 (ec11169_2319_1_2869 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_699 ec11169_2319_1_66 (ec11169_2319_1_2463 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2775 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec11169_2319_1_3072 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3139 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1642 ec11169_2319_1_1503) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2916 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3056 sa C i m)

private theorem ec11169_2319_1_3142 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1686 ec11169_2319_1_1816) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1686 ec11169_2319_1_1816 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1680 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1364 ec11169_2319_1_1343 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_823 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2522 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2734 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_805 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2494 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2746 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2043 C m))) (ec11169_2319_1_3109 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3144 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1512 ec11169_2319_1_1815) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1512 ec11169_2319_1_1815 Bool.false Bool.true (ec11169_2319_1_2619 sa C i m ec11169_2319_1_1508 Bool.false (nat_lit 33554431) (ec11169_2319_1_2613 sa C i m ec11169_2319_1_353 ec11169_2319_1_591 ec11169_2319_1_1154 ec11169_2319_1_1199 (ec11169_2319_1_2616 sa C i m ec11169_2319_1_214 ec11169_2319_1_1132 (nat_lit 1048576) (ec11169_2319_1_2609 sa C i m ec11169_2319_1_417 ec11169_2319_1_214 (ec11169_2319_1_2341 sa C i m) (ec11169_2319_1_2823 sa C i m))) (ec11169_2319_1_2608 sa C i m ec11169_2319_1_549 ec11169_2319_1_591 (ec11169_2319_1_2382 sa C i m) (ec11169_2319_1_2801 sa C i m)) ec11169_2319_1_1418)) (ec11169_2319_1_3093 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3145 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1846 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1853 ec11169_2319_1_1846) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1853 ec11169_2319_1_1846 Bool.true Bool.false (ec11169_2319_1_3144 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3146 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1739 ec11169_2319_1_1687) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3104 sa C i m (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1681 Bool.false (nat_lit 1048575) (ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1447 ec11169_2319_1_1228 (ec11169_2319_1_2676 sa C i m (ec11169_2319_1_2004 m) ec11169_2319_1_1442 (nat_lit 5) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_926 (ec11169_2319_1_2004 m) (ec11169_2319_1_2624 sa C i m) (ec11169_2319_1_2716 sa C i m))) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_523 (ec11169_2319_1_2026 m) (ec11169_2319_1_2377 sa C i m) (ec11169_2319_1_2875 sa C i m)) (ec11169_2319_1_2518 m)))

private theorem ec11169_2319_1_3147 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1545 ec11169_2319_1_1826) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1545 ec11169_2319_1_1826 Bool.false Bool.false (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1522 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1236 ec11169_2319_1_1150 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_606 ec11169_2319_1_65 (ec11169_2319_1_2414 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2798 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_436 ec11169_2319_1_354 (ec11169_2319_1_2304 C m) (ec11169_2319_1_2839 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_582)) (ec11169_2319_1_3098 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3148 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1860 ec11169_2319_1_1842) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1860 ec11169_2319_1_1842 Bool.false Bool.false (ec11169_2319_1_3147 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3149 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1716 ec11169_2319_1_1751) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3073 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3016 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3151 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1567 ec11169_2319_1_1809) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2919 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3094 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3153 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1742 ec11169_2319_1_1814) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2953 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3090 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3156 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1683 ec11169_2319_1_1717) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1683 ec11169_2319_1_1717 Bool.false Bool.true (ec11169_2319_1_2674 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_136 C)) (ec11169_2319_1_717 C) ec11169_2319_1_1443 ec11169_2319_1_1265 (ec11169_2319_1_2676 sa C i m (ec11169_2319_1_136 C) ec11169_2319_1_1437 (nat_lit 1048576) (ec11169_2319_1_2666 sa C i m ec11169_2319_1_897 (ec11169_2319_1_136 C) (ec11169_2319_1_2607 sa C i m) (ec11169_2319_1_2730 sa C i m))) (ec11169_2319_1_2867 sa C i m) (ec11169_2319_1_744 C (ec11169_2319_1_136 C) (ec11169_2319_1_721 C ec11169_2319_1_355 (ec11169_2319_1_232 C) (ec11169_2319_1_1395 C))).1) (ec11169_2319_1_3126 sa C i m)

private theorem ec11169_2319_1_3157 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1649 ec11169_2319_1_1790) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1649 ec11169_2319_1_1790 Bool.false Bool.true (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1641 Bool.false (nat_lit 5242879) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_1103 ec11169_2319_1_1444 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_72 (ec11169_2319_1_2062 sa i) ec11169_2319_1_852 (ec11169_2319_1_2884 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_947 (ec11169_2319_1_2004 m) (ec11169_2319_1_2645 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2652 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_3127 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3158 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1847 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1820 ec11169_2319_1_1847) (Bool.or Bool.true Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1820 ec11169_2319_1_1847 Bool.true Bool.true (ec11169_2319_1_3156 sa C i m)

private theorem ec11169_2319_1_3159 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1612 ec11169_2319_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2940 sa C i m (ec11169_2319_1_3106 sa C i m)

private theorem ec11169_2319_1_3160 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1699 ec11169_2319_1_1858) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1699 ec11169_2319_1_1858 Bool.false Bool.true (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1690 Bool.false (nat_lit 4194303) (ec11169_2319_1_2674 sa C i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1237 ec11169_2319_1_1453 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_561 ec11169_2319_1_354 (ec11169_2319_1_2402 sa C i m) (ec11169_2319_1_2866 sa C i m)) (ec11169_2319_1_2667 sa C i m ec11169_2319_1_988 (ec11169_2319_1_150 sa) (ec11169_2319_1_2647 sa C i m) (ec11169_2319_1_2668 sa C i m)) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3136 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3161 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1881 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1880 ec11169_2319_1_1881) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1880 ec11169_2319_1_1881 Bool.true Bool.true (ec11169_2319_1_3160 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3164 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1590 ec11169_2319_1_1829) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1590 ec11169_2319_1_1829 Bool.false Bool.false (ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1578 Bool.false (nat_lit 5242879) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1294 ec11169_2319_1_1192 (ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_662 ec11169_2319_1_65 (ec11169_2319_1_2473 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2804 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_468 ec11169_2319_1_354 (ec11169_2319_1_2343 sa C i m) (ec11169_2319_1_2865 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_582)) (ec11169_2319_1_3117 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3165 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1869 ec11169_2319_1_1845) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1869 ec11169_2319_1_1845 Bool.false Bool.false (ec11169_2319_1_3164 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3166 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1563 ec11169_2319_1_1684) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2947 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3113 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3167 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1839 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1810 ec11169_2319_1_1839) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1810 ec11169_2319_1_1839 Bool.true Bool.true (ec11169_2319_1_3166 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3168 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1672 ec11169_2319_1_1793) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1672 ec11169_2319_1_1793 Bool.false Bool.true (ec11169_2319_1_2681 sa C i m ec11169_2319_1_1661 Bool.false (nat_lit 4194303) (ec11169_2319_1_2679 sa C i m (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_1187 ec11169_2319_1_1445 (ec11169_2319_1_2666 sa C i m ec11169_2319_1_434 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2325 C m) (ec11169_2319_1_2883 sa C i m)) (ec11169_2319_1_2731 sa C i m) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_3139 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3169 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1792 ec11169_2319_1_1864) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3032 sa C i m (ec11169_2319_1_3101 sa C i m)

private theorem ec11169_2319_1_3170 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1643 ec11169_2319_1_1837) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2910 sa C i m (ec11169_2319_1_3128 sa C i m)

private theorem ec11169_2319_1_3171 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1852 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1874 ec11169_2319_1_1852) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1874 ec11169_2319_1_1852 Bool.false Bool.false (ec11169_2319_1_3170 sa C i m)

private theorem ec11169_2319_1_3172 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1637 ec11169_2319_1_1831) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1637 ec11169_2319_1_1831 Bool.false Bool.true (ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1619 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2635 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1153 ec11169_2319_1_1399 (ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_436 ec11169_2319_1_354 (ec11169_2319_1_2304 C m) (ec11169_2319_1_2839 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_891 (ec11169_2319_1_150 sa) (ec11169_2319_1_2543 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2712 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3149 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3173 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1872 ec11169_2319_1_1850) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1872 ec11169_2319_1_1850 Bool.true Bool.false (ec11169_2319_1_3172 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3174 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1802 ec11169_2319_1_1857) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3008 sa C i m (ec11169_2319_1_3129 sa C i m)

private theorem ec11169_2319_1_3175 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) ec11169_2319_1_1895 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1885 ec11169_2319_1_1895) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m ec11169_2319_1_1885 ec11169_2319_1_1895 Bool.false Bool.true (ec11169_2319_1_3174 sa C i m)

private theorem ec11169_2319_1_3176 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1822 ec11169_2319_1_1838) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3081 sa C i m (ec11169_2319_1_3118 sa C i m)

private theorem ec11169_2319_1_3177 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) ec11169_2319_1_1890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1884 ec11169_2319_1_1890) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m ec11169_2319_1_1884 ec11169_2319_1_1890 Bool.false Bool.true (ec11169_2319_1_3176 sa C i m)

private theorem ec11169_2319_1_3180 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1488 ec11169_2319_1_1823) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3065 sa C i m (ec11169_2319_1_3146 sa C i m)

private theorem ec11169_2319_1_3181 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add ec11169_2319_1_1830 ec11169_2319_1_1867) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3135 sa C i m (ec11169_2319_1_3105 sa C i m)

private theorem ec11169_2319_1_3184 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1855 ec11169_2319_1_1875) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3125 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3130 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3185 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1849 ec11169_2319_1_1865) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3112 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3142 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3189 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1835 ec11169_2319_1_1870) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3121 sa C i m (ec11169_2319_1_3153 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3191 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1860 ec11169_2319_1_1842) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3148 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3138 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3192 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1899 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1894 ec11169_2319_1_1899) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1894 ec11169_2319_1_1899 Bool.false Bool.true (ec11169_2319_1_3191 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3193 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1872 ec11169_2319_1_1850) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3173 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3122 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3194 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1869 ec11169_2319_1_1845) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3165 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3151 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3195 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1902 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1898 ec11169_2319_1_1902) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1898 ec11169_2319_1_1902 Bool.false Bool.true (ec11169_2319_1_3194 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3196 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1810 ec11169_2319_1_1839) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3167 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3157 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3197 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1883 ec11169_2319_1_1905) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1883 ec11169_2319_1_1905 Bool.true Bool.false (ec11169_2319_1_3196 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3198 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1820 ec11169_2319_1_1847) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3158 sa C i m (ec11169_2319_1_3168 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3199 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1901 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1887 ec11169_2319_1_1901) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1887 ec11169_2319_1_1901 Bool.true Bool.false (ec11169_2319_1_3198 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3200 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1874 ec11169_2319_1_1852) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3171 sa C i m (ec11169_2319_1_3159 sa C i m)

private theorem ec11169_2319_1_3201 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1868 ec11169_2319_1_1854) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3115 sa C i m (ec11169_2319_1_3180 sa C i m)

private theorem ec11169_2319_1_3202 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1910 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1903 ec11169_2319_1_1910) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1903 ec11169_2319_1_1910 Bool.false Bool.true (ec11169_2319_1_3200 sa C i m)

private theorem ec11169_2319_1_3203 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add ec11169_2319_1_1885 ec11169_2319_1_1895) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3175 sa C i m (ec11169_2319_1_3189 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3206 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1883 ec11169_2319_1_1905) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3197 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3184 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3207 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1926 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1922 ec11169_2319_1_1926) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1922 ec11169_2319_1_1926 Bool.true Bool.true (ec11169_2319_1_3206 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3208 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1894 ec11169_2319_1_1899) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3192 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3193 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3378 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1887 ec11169_2319_1_1901) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3199 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3201 sa C i m)

private theorem ec11169_2319_1_3379 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) ec11169_2319_1_1928 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add ec11169_2319_1_1923 ec11169_2319_1_1928) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2680 sa C i m ec11169_2319_1_1923 ec11169_2319_1_1928 Bool.true Bool.true (ec11169_2319_1_3378 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3384 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2596 sa C i m

private theorem ec11169_2319_1_3385 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2591 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2597 sa C i m

private theorem ec11169_2319_1_3386 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2591 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2601 sa C i m

private theorem ec11169_2319_1_3387 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m) (Nat.add ec11169_2319_1_1911 ec11169_2319_1_1921) (ec11169_2319_1_3384 sa C i m ec11169_2319_1_1911 ec11169_2319_1_1921 Bool.true Bool.true (ec11169_2319_1_3384 sa C i m ec11169_2319_1_1876 ec11169_2319_1_1886 Bool.true Bool.false (ec11169_2319_1_3384 sa C i m ec11169_2319_1_1741 ec11169_2319_1_1834 Bool.true Bool.true (ec11169_2319_1_3384 sa C i m ec11169_2319_1_1614 ec11169_2319_1_1040 Bool.true Bool.true (ec11169_2319_1_3386 sa C i m ec11169_2319_1_1598 Bool.true (nat_lit 511) (ec11169_2319_1_3385 sa C i m (ec11169_2319_1_3382 C m) (ec11169_2319_1_3380 C m) ec11169_2319_1_1189 ec11169_2319_1_1325 (ec11169_2319_1_2588 sa C i m ec11169_2319_1_550 (ec11169_2319_1_3382 C m) (ec11169_2319_1_2368 sa i m) (ec11169_2319_1_2796 sa C i m)) (ec11169_2319_1_2590 sa C i m ec11169_2319_1_804 (ec11169_2319_1_3380 C m) (ec11169_2319_1_2484 sa C i m) (ec11169_2319_1_2729 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2319_1_3381 C m) (ec11169_2319_1_3383 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_2319_1_3383 C m) (ec11169_2319_1_3381 C m) h) (ec11169_2319_1_2148 C m (ec11169_2319_1_2643 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a) (ec11169_2319_1_2021 C m))))) (ec11169_2319_1_3386 sa C i m ec11169_2319_1_992 Bool.true (nat_lit 17592186041731674764) (ec11169_2319_1_3385 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_955 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2591 sa C i m)) (ec11169_2319_1_2860 sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec11169_2319_1_3120 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)) (ec11169_2319_1_3169 sa C i m)) (ec11169_2319_1_3203 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)) ((by decide +kernel))

private theorem ec11169_2319_1_3388 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_3387 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3389 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) → And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))) (ec11169_2319_1_3388 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3395 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2621 sa C i m

private theorem ec11169_2319_1_3396 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_922 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2608 sa C i m

private theorem ec11169_2319_1_3397 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2615 sa C i m

private theorem ec11169_2319_1_3398 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_922 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2609 sa C i m

private theorem ec11169_2319_1_3399 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2613 sa C i m

private theorem ec11169_2319_1_3400 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2619 sa C i m

private theorem ec11169_2319_1_3401 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2611 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2611 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2617 sa C i m

private theorem ec11169_2319_1_3402 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2376 K ec_h0 ec_h1 Q sa C B₀ i genericMarker

private theorem ec11169_2319_1_3403 :
    ∀ (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2053 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 m)) :=
  fun (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m))) ↦ ec11169_2319_1_2091 C m (ec11169_2319_1_37 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m) h) (ec11169_2319_1_2065 C m)

private theorem ec11169_2319_1_3404 :
    ∀ (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) :=
  fun (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m))) ↦ ec11169_2319_1_2039 C m (ec11169_2319_1_2114 C m (ec11169_2319_1_1959 m) (ec11169_2319_1_2378 C m) (ec11169_2319_1_3403 C m h))

private theorem ec11169_2319_1_3405 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m) (Nat.add ec11169_2319_1_1915 ec11169_2319_1_1920) (ec11169_2319_1_3395 sa C i m ec11169_2319_1_1915 ec11169_2319_1_1920 Bool.true Bool.true (ec11169_2319_1_3395 sa C i m ec11169_2319_1_1877 ec11169_2319_1_1891 Bool.true Bool.false (ec11169_2319_1_3395 sa C i m ec11169_2319_1_1761 ec11169_2319_1_1833 Bool.true Bool.true (ec11169_2319_1_3395 sa C i m ec11169_2319_1_1688 ec11169_2319_1_1041 Bool.true Bool.true (ec11169_2319_1_3400 sa C i m ec11169_2319_1_1682 Bool.true (nat_lit 127) (ec11169_2319_1_3401 sa C i m (ec11169_2319_1_3393 C m) (ec11169_2319_1_2004 m) ec11169_2319_1_1311 ec11169_2319_1_1387 (ec11169_2319_1_3398 sa C i m ec11169_2319_1_784 (ec11169_2319_1_3393 C m) (ec11169_2319_1_2478 sa C i m) (ec11169_2319_1_2743 sa C i m)) (ec11169_2319_1_2697 sa C i m) (ec11169_2319_1_2112 C m (ec11169_2319_1_1959 m) (ec11169_2319_1_3403 C m h) (ec11169_2319_1_2196 C m (ec11169_2319_1_2148 C m (ec11169_2319_1_3404 C m h) (ec11169_2319_1_2021 C m)) (ec11169_2319_1_2280 C m))))) (ec11169_2319_1_3400 sa C i m ec11169_2319_1_980 Bool.true (nat_lit 3518437208346334952) (ec11169_2319_1_3401 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_952 (ec11169_2319_1_3397 sa C i m) (ec11169_2319_1_2871 sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec11169_2319_1_3132 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)) (ec11169_2319_1_3181 sa C i m)) (ec11169_2319_1_3177 sa C i m (ec11169_2319_1_3145 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3395 sa C i m ec11169_2319_1_1769 ec11169_2319_1_1750 Bool.false Bool.false (ec11169_2319_1_3400 sa C i m ec11169_2319_1_1766 Bool.false (nat_lit 511) (ec11169_2319_1_2620 sa C i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_3394 sa i) ec11169_2319_1_1621 ec11169_2319_1_1335 (ec11169_2319_1_2618 sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1340 ec11169_2319_1_1210 (ec11169_2319_1_3398 sa C i m ec11169_2319_1_818 (ec11169_2319_1_150 sa) (ec11169_2319_1_2529 sa C i m) (ec11169_2319_1_2721 sa C i m)) (ec11169_2319_1_3398 sa C i m ec11169_2319_1_590 (ec11169_2319_1_2005 i) (ec11169_2319_1_2390 sa C i m) (ec11169_2319_1_2793 sa C i m))) (ec11169_2319_1_3396 sa C i m ec11169_2319_1_808 (ec11169_2319_1_3394 sa i) (ec11169_2319_1_2501 sa C i m) (ec11169_2319_1_2733 sa C i m)) (ec11169_2319_1_3402 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_3395 sa C i m ec11169_2319_1_1628 ec11169_2319_1_1113 Bool.false Bool.false (ec11169_2319_1_3400 sa C i m ec11169_2319_1_1604 Bool.false (nat_lit 127) (ec11169_2319_1_3399 sa C i m (ec11169_2319_1_3391 C m) (ec11169_2319_1_3392 C m) ec11169_2319_1_1359 ec11169_2319_1_1173 (ec11169_2319_1_3398 sa C i m ec11169_2319_1_843 (ec11169_2319_1_3391 C m) (ec11169_2319_1_2535 sa C i m) (ec11169_2319_1_2711 sa C i m)) (ec11169_2319_1_3396 sa C i m ec11169_2319_1_528 (ec11169_2319_1_3392 C m) (ec11169_2319_1_2361 sa C i m) (ec11169_2319_1_2807 sa C i m)) (ec11169_2319_1_2222 C m (ec11169_2319_1_3404 C m h)))) (ec11169_2319_1_3400 sa C i m ec11169_2319_1_1066 Bool.false (nat_lit 127) (ec11169_2319_1_3399 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3390 C m) (nat_lit 0) ec11169_2319_1_1015 (ec11169_2319_1_3397 sa C i m) (ec11169_2319_1_3396 sa C i m ec11169_2319_1_96 (ec11169_2319_1_3390 C m) (ec11169_2319_1_2117 sa i) (ec11169_2319_1_2847 sa C i m)) (ec11169_2319_1_2109 C m (ec11169_2319_1_2034 m (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_2685 sa i (ec11169_2319_1_2693 sa i (ec11169_2319_1_2255 sa i (ec11169_2319_1_2524 sa i (ec11169_2319_1_2358 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (ec11169_2319_1_2692 sa i (ec11169_2319_1_3402 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1)))))))) ((by decide +kernel))

private theorem ec11169_2319_1_3406 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (ec11169_2319_1_3405 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3407 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))) → And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))) (ec11169_2319_1_3406 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3423 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2637 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3424 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_951 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2631 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3425 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2627 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2640 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3426 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_951 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2629 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3427 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1918 ec11169_2319_1_1924) (ec11169_2319_1_3423 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1918 ec11169_2319_1_1924 Bool.true Bool.true (ec11169_2319_1_3423 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1878 ec11169_2319_1_1896 Bool.true Bool.true (ec11169_2319_1_3067 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2986 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3423 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1721 ec11169_2319_1_1548 Bool.false Bool.true (ec11169_2319_1_3425 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1718 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2641 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3421 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_1431 ec11169_2319_1_1407 (ec11169_2319_1_3424 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_927 (ec11169_2319_1_3421 sa i) (ec11169_2319_1_2593 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2628 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_3426 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_899 (ec11169_2319_1_2004 m) (ec11169_2319_1_2565 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2699 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_3425 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1521 Bool.true (nat_lit 1048575) (ec11169_2319_1_2636 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3420 C m) (ec11169_2319_1_3422 K ec_h0 ec_h1 Q) ec11169_2319_1_1195 ec11169_2319_1_1207 (ec11169_2319_1_3424 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_516 (ec11169_2319_1_3420 C m) (ec11169_2319_1_2363 C m) (ec11169_2319_1_2824 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_3426 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_556 (ec11169_2319_1_3422 K ec_h0 ec_h1 Q) (ec11169_2319_1_2381 C m) (ec11169_2319_1_2814 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_2319_1_3422 K ec_h0 ec_h1 Q) (ec11169_2319_1_3420 C m) h)))))) (ec11169_2319_1_3185 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)) (ec11169_2319_1_3208 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)) ((by decide +kernel))

private theorem ec11169_2319_1_3428 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_3427 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3429 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q) → And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) (ec11169_2319_1_3428 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3437 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1993 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_3438 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2655 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3439 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2661 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3441 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_985 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2651 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3442 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_985 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2648 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3443 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_904 (ec11169_2319_1_2603 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2726 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3444 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2650 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2663 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3445 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) → @LT.lt Real Real.instLT (ec11169_2319_1_3436 K ec_h0 ec_h1 Q) (ec11169_2319_1_2054 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_2319_1_2054 C m) (ec11169_2319_1_3436 K ec_h0 ec_h1 Q) h

private theorem ec11169_2319_1_3446 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2451 K ec_h0 ec_h1 Q sa C B₀ i genericMarker

private theorem ec11169_2319_1_3447 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1922 ec11169_2319_1_1926) (ec11169_2319_1_3207 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3195 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3439 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1861 ec11169_2319_1_1859 Bool.true Bool.false (ec11169_2319_1_3439 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1655 ec11169_2319_1_1819 Bool.false Bool.true (ec11169_2319_1_3438 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1647 Bool.false (nat_lit 5242879) (ec11169_2319_1_3444 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1200 ec11169_2319_1_1416 (ec11169_2319_1_3441 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_468 ec11169_2319_1_354 (ec11169_2319_1_2343 sa C i m) (ec11169_2319_1_2865 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_3442 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_876 (ec11169_2319_1_150 sa) (ec11169_2319_1_3440 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_3443 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3439 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1575 ec11169_2319_1_1748 Bool.true Bool.true (ec11169_2319_1_3438 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1561 Bool.true (nat_lit 1048575) (ec11169_2319_1_2905 K ec_h0 ec_h1 Q sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2319_1_3436 K ec_h0 ec_h1 Q) (ec11169_2319_1_3433 C m) (ec11169_2319_1_3445 K ec_h0 ec_h1 Q C m h) (ec11169_2319_1_3437 K ec_h0 ec_h1 Q)))) (ec11169_2319_1_3077 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m))) (ec11169_2319_1_3439 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1787 ec11169_2319_1_1777 Bool.false Bool.false (ec11169_2319_1_3438 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1784 Bool.false (nat_lit 5242879) (ec11169_2319_1_2658 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_3435 sa i) ec11169_2319_1_1666 ec11169_2319_1_1392 (ec11169_2319_1_2657 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1410 ec11169_2319_1_1251 (ec11169_2319_1_3441 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_876 (ec11169_2319_1_150 sa) (ec11169_2319_1_3440 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_3443 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_3441 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_612 (ec11169_2319_1_2005 i) (ec11169_2319_1_2423 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2821 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_3442 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_842 (ec11169_2319_1_3435 sa i) (ec11169_2319_1_2541 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2740 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_3446 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_3439 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1710 ec11169_2319_1_1185 Bool.false Bool.false (ec11169_2319_1_3438 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1707 Bool.false (nat_lit 1048575) (ec11169_2319_1_3444 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3431 C m) (ec11169_2319_1_3432 C m) ec11169_2319_1_1422 ec11169_2319_1_1382 (ec11169_2319_1_3441 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_904 (ec11169_2319_1_3431 C m) (ec11169_2319_1_2603 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2715 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_3442 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_830 (ec11169_2319_1_3432 C m) (ec11169_2319_1_2531 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2752 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2222 C m (ec11169_2319_1_2024 C m (ec11169_2319_1_2246 C m (ec11169_2319_1_2076 C m (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_3434 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2078 C m).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3433 C m) (ec11169_2319_1_3434 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3436 K ec_h0 ec_h1 Q) (ec11169_2319_1_3433 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3436 K ec_h0 ec_h1 Q) (ec11169_2319_1_3437 K ec_h0 ec_h1 Q)) (ec11169_2319_1_3445 K ec_h0 ec_h1 Q C m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec11169_2319_1_3433 C m) (ec11169_2319_1_3434 C m) (ec11169_2319_1_2352 C m)))))))))) (ec11169_2319_1_3438 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1159 Bool.false (nat_lit 1048575) (ec11169_2319_1_3444 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3430 C m) (nat_lit 0) ec11169_2319_1_1144 (ec11169_2319_1_2662 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_3442 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_187 (ec11169_2319_1_3430 C m) (ec11169_2319_1_2115 sa i) (ec11169_2319_1_2881 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2109 C m (ec11169_2319_1_2034 m (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_2685 sa i (ec11169_2319_1_2689 sa i (ec11169_2319_1_2255 sa i (ec11169_2319_1_2524 sa i (ec11169_2319_1_2421 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (ec11169_2319_1_2692 sa i (ec11169_2319_1_3446 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1)))))))) ((by decide +kernel))

private theorem ec11169_2319_1_3448 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) (ec11169_2319_1_3447 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3453 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2212 sa i

private theorem ec11169_2319_1_3454 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2216 sa i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2216 sa i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2216 sa i) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2227 sa i

private theorem ec11169_2319_1_3456 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2213 sa i

private theorem ec11169_2319_1_3457 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) ec11169_2319_1_100 (ec11169_2319_1_2177 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2398 sa i

private theorem ec11169_2319_1_3461 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2216 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2233 sa i

private theorem ec11169_2319_1_3463 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) ec11169_2319_1_16 (ec11169_2319_1_2092 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2490 sa i

private theorem ec11169_2319_1_3464 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1959 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1959 m) → @LE.le Real Real.instLE (ec11169_2319_1_1959 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_67 C) (ec11169_2319_1_1959 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)))))))) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2086 C m

private theorem ec11169_2319_1_3467 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2207 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2219 sa i

private theorem ec11169_2319_1_3468 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_1034 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2667 sa C i m

private theorem ec11169_2319_1_3469 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2681 sa C i m

private theorem ec11169_2319_1_3470 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2669 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2680 sa C i m

private theorem ec11169_2319_1_3471 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_1034 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2666 sa C i m

private theorem ec11169_2319_1_3472 :
    ∀ (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2053 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_3450 C m)) :=
  fun (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m))) ↦ ec11169_2319_1_2091 C m (ec11169_2319_1_3450 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_2319_1_3450 C m) (ec11169_2319_1_2053 C m) h) (ec11169_2319_1_2065 C m)

private theorem ec11169_2319_1_3473 :
    ∀ (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3465 C m) :=
  fun (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3458 C m) (ec11169_2319_1_3465 C m) (ec11169_2319_1_2114 C m (ec11169_2319_1_3458 C m) (ec11169_2319_1_2378 C m) (ec11169_2319_1_3472 C m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec11169_2319_1_3458 C m) (ec11169_2319_1_3465 C m) (ec11169_2319_1_2006 C m))

private theorem ec11169_2319_1_3474 :
    ∀ (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1959 m) :=
  fun (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2319_1_1959 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_1959 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_3465 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec11169_2319_1_2084 C m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1) (ec11169_2319_1_3473 C m h))

private theorem ec11169_2319_1_3475 :
    ∀ (C m : Nat), Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) :=
  fun (C m : Nat) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m))) ↦ ec11169_2319_1_2039 C m (ec11169_2319_1_3474 C m h)

private theorem ec11169_2319_1_3476 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m) (Nat.add ec11169_2319_1_1923 ec11169_2319_1_1928) (ec11169_2319_1_3379 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3202 sa C i m (ec11169_2319_1_3161 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3470 sa C i m ec11169_2319_1_1840 ec11169_2319_1_1786 Bool.false Bool.true (ec11169_2319_1_3470 sa C i m ec11169_2319_1_1804 ec11169_2319_1_1534 Bool.false Bool.false (ec11169_2319_1_3469 sa C i m ec11169_2319_1_1798 Bool.false (nat_lit 1048575) (ec11169_2319_1_2675 sa C i m (ec11169_2319_1_3449 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_136 C) (ec11169_2319_1_2004 m)) ec11169_2319_1_1426 ec11169_2319_1_1734 (ec11169_2319_1_3471 sa C i m ec11169_2319_1_887 (ec11169_2319_1_3449 C m) (ec11169_2319_1_2583 sa C i m) (ec11169_2319_1_2744 sa C i m)) (ec11169_2319_1_2678 sa C i m (ec11169_2319_1_136 C) (ec11169_2319_1_2004 m) ec11169_2319_1_1436 ec11169_2319_1_1445 (ec11169_2319_1_3468 sa C i m ec11169_2319_1_897 (ec11169_2319_1_136 C) (ec11169_2319_1_2607 sa C i m) (ec11169_2319_1_2730 sa C i m)) (ec11169_2319_1_2731 sa C i m)) ((ec11169_2319_1_3464 C m).2.2.2.2.1 (ec11169_2319_1_3473 C m h)))) (ec11169_2319_1_3469 sa C i m ec11169_2319_1_1514 Bool.false (nat_lit 1048575) (ec11169_2319_1_3007 sa C i m (ec11169_2319_1_2222 C m (ec11169_2319_1_3475 C m h))))) (ec11169_2319_1_3470 sa C i m ec11169_2319_1_1246 ec11169_2319_1_1711 Bool.true Bool.true (ec11169_2319_1_3469 sa C i m ec11169_2319_1_1215 Bool.true (nat_lit 1048575) (ec11169_2319_1_2682 sa C i m (ec11169_2319_1_3451 C m) (nat_lit 0) ec11169_2319_1_1213 (ec11169_2319_1_2672 sa C i m) (ec11169_2319_1_3468 sa C i m ec11169_2319_1_478 (ec11169_2319_1_3451 C m) (ec11169_2319_1_2359 sa C i m) (ec11169_2319_1_2878 sa C i m)) ((ec11169_2319_1_2066 C m).1 (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_325 (ec11169_2319_1_2207 sa i) (ec11169_2319_1_546 ec11169_2319_1_1032) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3466 sa i) (nat_lit 0) ec11169_2319_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_3452 sa i)) (ec11169_2319_1_3467 sa i (nat_lit 1) (ec11169_2319_1_3466 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_3463 sa i)) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_3454 sa i ec11169_2319_1_520 ec11169_2319_1_1032 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_3452 sa i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_150 sa) (nat_lit 0) ec11169_2319_1_489 (ec11169_2319_1_3461 sa i) (ec11169_2319_1_3453 sa i ec11169_2319_1_100 (ec11169_2319_1_150 sa) (ec11169_2319_1_3462 sa i) (ec11169_2319_1_3456 sa i)) (ec11169_2319_1_578 sa (ec11169_2319_1_540 (ec11169_2319_1_320 ec11169_2319_1_730 (Nat.add ec11169_2319_1_543 ec11169_2319_1_1091) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 (nat_lit 0) ec11169_2319_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_858) (ec11169_2319_1_856 (nat_lit 1) ec11169_2319_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1671) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_877 ec11169_2319_1_543 ec11169_2319_1_1091 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_858 ec11169_2319_1_490 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_858 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 (nat_lit 0) ec11169_2319_1_388 ec11169_2319_1_874 (ec11169_2319_1_859 ec11169_2319_1_28 ec11169_2319_1_66 ec11169_2319_1_346 ec11169_2319_1_1468) ec11169_2319_1_1909)) (ec11169_2319_1_877 ec11169_2319_1_529 ec11169_2319_1_837 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_858 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_496 ec11169_2319_1_874 (ec11169_2319_1_859 ec11169_2319_1_102 ec11169_2319_1_62 ec11169_2319_1_569 ec11169_2319_1_872) ec11169_2319_1_1929) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_858 ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_703 ec11169_2319_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec11169_2319_1_858 ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_503 ec11169_2319_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_858 ec11169_2319_1_66 ec11169_2319_1_415 (nat_lit 5) (ec11169_2319_1_856 ec11169_2319_1_28 ec11169_2319_1_66 ec11169_2319_1_346 ec11169_2319_1_1468)) (ec11169_2319_1_856 ec11169_2319_1_102 ec11169_2319_1_62 ec11169_2319_1_569 ec11169_2319_1_872)) (ec11169_2319_1_859 (nat_lit 1) ec11169_2319_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1671) ec11169_2319_1_450)))) ec11169_2319_1_814) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3454 sa i ec11169_2319_1_470 ec11169_2319_1_820 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_3452 sa i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) (nat_lit 0) ec11169_2319_1_416 (ec11169_2319_1_3461 sa i) (ec11169_2319_1_3453 sa i ec11169_2319_1_16 (ec11169_2319_1_2005 i) (ec11169_2319_1_3455 sa i) (ec11169_2319_1_3457 sa i)) (ec11169_2319_1_2372 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_3452 sa i) (ec11169_2319_1_2061 sa i) (ec11169_2319_1_3466 sa i) ec11169_2319_1_663 ec11169_2319_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_3452 sa i) (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_477 ec11169_2319_1_408 (ec11169_2319_1_3467 sa i ec11169_2319_1_100 (ec11169_2319_1_150 sa) (ec11169_2319_1_3462 sa i) (ec11169_2319_1_3456 sa i)) (ec11169_2319_1_3467 sa i ec11169_2319_1_16 (ec11169_2319_1_2005 i) (ec11169_2319_1_3455 sa i) (ec11169_2319_1_3457 sa i))) (ec11169_2319_1_3453 sa i (nat_lit 1) (ec11169_2319_1_3466 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_3463 sa i)) (ec11169_2319_1_2387 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2319_1_67 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_67 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_3465 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_67 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1959 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_3465 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_3464 C m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1959 m) (ec11169_2319_1_3474 C m h))) (ec11169_2319_1_3473 C m h)))))) (ec11169_2319_1_3469 sa C i m ec11169_2319_1_1706 Bool.true (nat_lit 1048575) (ec11169_2319_1_2673 sa C i m (ec11169_2319_1_3460 C m) (ec11169_2319_1_3459 C m) ec11169_2319_1_1391 ec11169_2319_1_1412 (ec11169_2319_1_3471 sa C i m ec11169_2319_1_824 (ec11169_2319_1_3460 C m) (ec11169_2319_1_2528 sa C i m) (ec11169_2319_1_2768 sa C i m)) (ec11169_2319_1_3468 sa C i m ec11169_2319_1_838 (ec11169_2319_1_3459 C m) (ec11169_2319_1_2542 sa C i m) (ec11169_2319_1_2756 sa C i m)) (ec11169_2319_1_2112 C m (ec11169_2319_1_3458 C m) (ec11169_2319_1_3472 C m h) (ec11169_2319_1_2196 C m (ec11169_2319_1_2148 C m (ec11169_2319_1_3475 C m h) (ec11169_2319_1_2021 C m)) (ec11169_2319_1_2280 C m)))))))))) ((by decide +kernel))

private theorem ec11169_2319_1_3477 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (ec11169_2319_1_3476 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3478 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))) → And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))) (ec11169_2319_1_3477 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3479 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3429 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3448 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3480 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3389 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3479 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3481 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3478 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3480 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3482_q846_oai :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3407 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3481 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.ec11169_2319_1_3482_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.ec11169_2319_1_3482_q846_oai
