-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:13.080628+00:00
-- url     : https://prove2.me/submissions/545c3dd2-e8e5-4c51-84ee-bc27cf1c8eb4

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
import Theorems.hex_2a.hex_69.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_ec11169_2319_1_3482_q846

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

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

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
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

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

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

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

private theorem ec11169_2319_1_101 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec11169_2319_1_129 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62

private theorem ec11169_2319_1_131 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1)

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

private theorem ec11169_2319_1_268 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec11169_2319_1_145

private theorem ec11169_2319_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_282 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec11169_2319_1_177

private theorem ec11169_2319_1_285 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_145), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 s ec11169_2319_1_145 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec11169_2319_1_145

private theorem ec11169_2319_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_294 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s ec11169_2319_1_158 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_295 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_145) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec11169_2319_1_145 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec11169_2319_1_145

private theorem ec11169_2319_1_297 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec11169_2319_1_145

private theorem ec11169_2319_1_299 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec11169_2319_1_158

private theorem ec11169_2319_1_309 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec11169_2319_1_230 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec11169_2319_1_230 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec11169_2319_1_230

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

private theorem ec11169_2319_1_347 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_145 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec11169_2319_1_145

private theorem ec11169_2319_1_348 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec11169_2319_1_211 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec11169_2319_1_211 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec11169_2319_1_211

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

private theorem ec11169_2319_1_617 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec11169_2319_1_591 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec11169_2319_1_591) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec11169_2319_1_591) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec11169_2319_1_591 (nat_lit 1048576)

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

private theorem ec11169_2319_1_691 :
    ∀ (B₀ : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_686 B₀) → @LE.le Real Real.instLE x (ec11169_2319_1_686 B₀) :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2319_1_686 B₀)

private theorem ec11169_2319_1_695 :
    ∀ (B₀ : Nat), @LE.le Real Real.instLE (ec11169_2319_1_686 B₀) (ec11169_2319_1_686 B₀) :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2319_1_686 B₀)

private theorem ec11169_2319_1_708 :
    ∀ (B₀ : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_686 B₀) → @LE.le Real Real.instLE y (ec11169_2319_1_686 B₀) :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2319_1_686 B₀)

private theorem ec11169_2319_1_710 :
    ∀ (B₀ n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) n x → @LT.lt Real Real.instLT (ec11169_2319_1_686 B₀) x :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2319_1_686 B₀)

private theorem ec11169_2319_1_713 :
    ∀ (B₀ : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_686 B₀) → @LT.lt Real Real.instLT (ec11169_2319_1_686 B₀) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_686 B₀)

private theorem ec11169_2319_1_714 :
    ∀ (B₀ n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2319_1_686 B₀)

private theorem ec11169_2319_1_715 :
    ∀ (B₀ : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_686 B₀) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_686 B₀)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_686 B₀)) :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2319_1_686 B₀) (nat_lit 1048576)

private theorem ec11169_2319_1_757 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE x (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2319_1_745 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_759 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

private theorem ec11169_2319_1_760 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE y (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2319_1_745 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

private theorem ec11169_2319_1_762 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_651) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_113 d) :=
  ec11169_2319_1_154 ec11169_2319_1_651

private theorem ec11169_2319_1_763 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2319_1_745 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_651 ec11169_2319_1_113 ec11169_2319_1_651 :=
  ec11169_2319_1_183 ec11169_2319_1_651

private theorem ec11169_2319_1_777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 ec11169_2319_1_112 ec11169_2319_1_652 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

private theorem ec11169_2319_1_783 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_651) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_113 d) :=
  ec11169_2319_1_155 ec11169_2319_1_651

private theorem ec11169_2319_1_785 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_786 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_745 K ec_h0 ec_h1 Q)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_745 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 1048576)

private theorem ec11169_2319_1_789 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) n x → @LT.lt Real Real.instLT (ec11169_2319_1_745 K ec_h0 ec_h1 Q) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_791 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec11169_2319_1_745 K ec_h0 ec_h1 Q) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_814 :
    @LE.le Real Real.instLE ec11169_2319_1_65 ec11169_2319_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2319_1_354 ec11169_2319_1_65 ec11169_2319_1_582

private theorem ec11169_2319_1_857 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_158 d) :=
  ec11169_2319_1_288 ec11169_2319_1_742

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

private theorem ec11169_2319_1_873 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_862 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_862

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

private theorem ec11169_2319_1_934 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854

private theorem ec11169_2319_1_937 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847

private theorem ec11169_2319_1_938 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 ec11169_2319_1_84 ec11169_2319_1_847 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847

private theorem ec11169_2319_1_939 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854

private theorem ec11169_2319_1_941 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854 ec11169_2319_1_116 ec11169_2319_1_854 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854

private theorem ec11169_2319_1_944 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_942 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_942 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_942

private theorem ec11169_2319_1_953 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_942 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2319_1_942 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_942

private theorem ec11169_2319_1_966 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_960 sa C) → @LE.le Real Real.instLE x (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2319_1_960 sa C)

private theorem ec11169_2319_1_969 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_946) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9444827413249156060123496448) ec11169_2319_1_946

private theorem ec11169_2319_1_975 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @LE.le Real Real.instLE (ec11169_2319_1_960 sa C) (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2319_1_960 sa C)

private theorem ec11169_2319_1_979 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_946) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 slots) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 9444827413249156060123496448) ec11169_2319_1_946

private theorem ec11169_2319_1_981 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_946) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9444827413249156060123496448) ec11169_2319_1_946

private theorem ec11169_2319_1_982 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_960 sa C) → @LE.le Real Real.instLE y (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2319_1_960 sa C)

private theorem ec11169_2319_1_991 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_946), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s ec11169_2319_1_946 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9444827413249156060123496448) ec11169_2319_1_946

private theorem ec11169_2319_1_994 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_946) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9444827413249156060123496448) ec11169_2319_1_946

private theorem ec11169_2319_1_998 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2319_1_960 sa C)

private theorem ec11169_2319_1_999 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_960 sa C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_960 sa C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_960 sa C)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2319_1_960 sa C) (nat_lit 1048576)

private theorem ec11169_2319_1_1001 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C) → @LT.lt Real Real.instLT (ec11169_2319_1_960 sa C) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C)

private theorem ec11169_2319_1_1003 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) n x → @LT.lt Real Real.instLT (ec11169_2319_1_960 sa C) x :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2319_1_960 sa C)

private theorem ec11169_2319_1_1005 :
    ∀ (B₀ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_910 B₀) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_910 B₀)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_179 (ec11169_2319_1_910 B₀)

private theorem ec11169_2319_1_1010 :
    ∀ (B₀ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_910 B₀) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_910 B₀)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_190 (ec11169_2319_1_910 B₀)

private theorem ec11169_2319_1_1022 :
    ∀ (B₀ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_910 B₀) ec11169_2319_1_108 (ec11169_2319_1_910 B₀) :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_162 (ec11169_2319_1_910 B₀)

private theorem ec11169_2319_1_1087 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_179 (ec11169_2319_1_964 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1098 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_162 (ec11169_2319_1_964 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1102 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_190 (ec11169_2319_1_964 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1112 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) d t :=
  fun (C : Nat) ↦ ec11169_2319_1_323 (ec11169_2319_1_954 C)

private theorem ec11169_2319_1_1115 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  fun (C : Nat) ↦ ec11169_2319_1_282 (ec11169_2319_1_954 C)

private theorem ec11169_2319_1_1116 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) ec11169_2319_1_177 (ec11169_2319_1_954 C) :=
  fun (C : Nat) ↦ ec11169_2319_1_258 (ec11169_2319_1_954 C)

private theorem ec11169_2319_1_1117 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  fun (C : Nat) ↦ ec11169_2319_1_274 (ec11169_2319_1_954 C)

private theorem ec11169_2319_1_1135 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1111 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1111 C)

private theorem ec11169_2319_1_1142 :
    ∀ (C k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_1111 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_1111 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_1111 C) (Nat.add k l) (Bool.or s t) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1111 C)

private theorem ec11169_2319_1_1231 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_573 ec11169_2319_1_47 ec11169_2319_1_342 :=
  ec11169_2319_1_167 ec11169_2319_1_573 ec11169_2319_1_47 ec11169_2319_1_62 ec11169_2319_1_342 ec11169_2319_1_670

private theorem ec11169_2319_1_1232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_574 ec11169_2319_1_47 ec11169_2319_1_267 :=
  ec11169_2319_1_167 ec11169_2319_1_574 ec11169_2319_1_47 ec11169_2319_1_64 ec11169_2319_1_267 ec11169_2319_1_657

private theorem ec11169_2319_1_1253 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_108 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_190 (ec11169_2319_1_1201 sa C)

private theorem ec11169_2319_1_1258 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_108 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_179 (ec11169_2319_1_1201 sa C)

private theorem ec11169_2319_1_1263 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_162 (ec11169_2319_1_1201 sa C)

private theorem ec11169_2319_1_1339 :
    ∀ (B₀ : Nat), @LE.le Real Real.instLE (ec11169_2319_1_553 B₀) (ec11169_2319_1_686 B₀) :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_708 B₀ ec11169_2319_1_254 (ec11169_2319_1_553 B₀) (ec11169_2319_1_695 B₀)

private theorem ec11169_2319_1_1384 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec11169_2319_1_113 ec11169_2319_1_651 ec11169_2319_1_47 ec11169_2319_1_398 :=
  ec11169_2319_1_167 ec11169_2319_1_651 ec11169_2319_1_47 ec11169_2319_1_216 ec11169_2319_1_398 ec11169_2319_1_774

private theorem ec11169_2319_1_1385 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 ec11169_2319_1_61 ec11169_2319_1_385 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385 ec11169_2319_1_777

private theorem ec11169_2319_1_1400 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)

private theorem ec11169_2319_1_1401 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_175 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)

private theorem ec11169_2319_1_1402 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)

private theorem ec11169_2319_1_1404 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_175 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)

private theorem ec11169_2319_1_1413 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1403 sa C)

private theorem ec11169_2319_1_1414 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_1403 sa C) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1403 sa C)

private theorem ec11169_2319_1_1438 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_604 K ec_h0 ec_h1 Q) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_760 K ec_h0 ec_h1 Q ec11169_2319_1_254 (ec11169_2319_1_604 K ec_h0 ec_h1 Q) (ec11169_2319_1_763 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 ec11169_2319_1_102 ec11169_2319_1_565 :=
  ec11169_2319_1_867 ec11169_2319_1_102 ec11169_2319_1_65 ec11169_2319_1_565 ec11169_2319_1_864

private theorem ec11169_2319_1_1466 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 ec11169_2319_1_102 ec11169_2319_1_570 :=
  ec11169_2319_1_863 ec11169_2319_1_102 ec11169_2319_1_66 ec11169_2319_1_570 ec11169_2319_1_865

private theorem ec11169_2319_1_1500 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_827 ec11169_2319_1_40 ec11169_2319_1_687 :=
  ec11169_2319_1_151 ec11169_2319_1_827 ec11169_2319_1_40 ec11169_2319_1_64 ec11169_2319_1_687 ec11169_2319_1_907

private theorem ec11169_2319_1_1501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 ec11169_2319_1_817 ec11169_2319_1_43 ec11169_2319_1_402 :=
  ec11169_2319_1_173 ec11169_2319_1_817 ec11169_2319_1_43 ec11169_2319_1_591 ec11169_2319_1_402 ec11169_2319_1_918

private theorem ec11169_2319_1_1502 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec11169_2319_1_104 ec11169_2319_1_816 ec11169_2319_1_40 ec11169_2319_1_272 :=
  ec11169_2319_1_151 ec11169_2319_1_816 ec11169_2319_1_40 ec11169_2319_1_615 ec11169_2319_1_272 ec11169_2319_1_908

private theorem ec11169_2319_1_1515 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854 ec11169_2319_1_60 ec11169_2319_1_369 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854 ec11169_2319_1_60 ec11169_2319_1_615 ec11169_2319_1_369 ec11169_2319_1_941

private theorem ec11169_2319_1_1516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 ec11169_2319_1_56 ec11169_2319_1_424 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424 ec11169_2319_1_938

private theorem ec11169_2319_1_1588 :
    ∀ (B₀ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_910 B₀) ec11169_2319_1_43 ec11169_2319_1_402 :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_173 (ec11169_2319_1_910 B₀) ec11169_2319_1_43 (ec11169_2319_1_686 B₀) ec11169_2319_1_402 (ec11169_2319_1_1022 B₀)

private theorem ec11169_2319_1_1591 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @LE.le Real Real.instLE (ec11169_2319_1_688 sa C) (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_982 sa C ec11169_2319_1_591 (ec11169_2319_1_688 sa C) (ec11169_2319_1_975 sa C)

private theorem ec11169_2319_1_1594 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @LE.le Real Real.instLE ec11169_2319_1_591 (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_966 sa C ec11169_2319_1_591 (ec11169_2319_1_688 sa C) (ec11169_2319_1_975 sa C)

private theorem ec11169_2319_1_1650 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) ec11169_2319_1_43 ec11169_2319_1_402 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_173 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) ec11169_2319_1_43 (ec11169_2319_1_745 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1098 K ec_h0 ec_h1 Q)

private theorem ec11169_2319_1_1651 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) ec11169_2319_1_100 (ec11169_2319_1_623 C) :=
  fun (C : Nat) ↦ ec11169_2319_1_1112 C ec11169_2319_1_100 (ec11169_2319_1_545 C) (ec11169_2319_1_623 C) (ec11169_2319_1_1116 C)

private theorem ec11169_2319_1_1667 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_742 ec11169_2319_1_28 ec11169_2319_1_319 :=
  ec11169_2319_1_867 ec11169_2319_1_28 ec11169_2319_1_62 ec11169_2319_1_319 ec11169_2319_1_1465

private theorem ec11169_2319_1_1668 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec11169_2319_1_158 ec11169_2319_1_737 ec11169_2319_1_28 ec11169_2319_1_265 :=
  ec11169_2319_1_863 ec11169_2319_1_28 ec11169_2319_1_65 ec11169_2319_1_265 ec11169_2319_1_1466

private theorem ec11169_2319_1_1749 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2319_1_108 (ec11169_2319_1_1201 sa C) ec11169_2319_1_43 ec11169_2319_1_402 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_173 (ec11169_2319_1_1201 sa C) ec11169_2319_1_43 (ec11169_2319_1_960 sa C) ec11169_2319_1_402 (ec11169_2319_1_1263 sa C)

private theorem ec11169_2319_1_1772 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_954 C) ec11169_2319_1_16 (ec11169_2319_1_340 C) :=
  fun (C : Nat) ↦ ec11169_2319_1_1112 C ec11169_2319_1_16 ec11169_2319_1_216 (ec11169_2319_1_340 C) (ec11169_2319_1_1651 C)

private theorem ec11169_2319_1_1788 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) ec11169_2319_1_92 ec11169_2319_1_655 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1402 sa C ec11169_2319_1_92 (ec11169_2319_1_960 sa C) ec11169_2319_1_655 (ec11169_2319_1_1400 sa C)

private theorem ec11169_2319_1_1824 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) ec11169_2319_1_3 ec11169_2319_1_431 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1402 sa C ec11169_2319_1_3 ec11169_2319_1_214 ec11169_2319_1_431 (ec11169_2319_1_1788 sa C)

private theorem ec11169_2319_1_1889 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652 (Nat.add ec11169_2319_1_449 ec11169_2319_1_592) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_214 (nat_lit 0) (ec11169_2319_1_128 ec11169_2319_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_770) (ec11169_2319_1_759 ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385 ec11169_2319_1_777) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_770 ec11169_2319_1_449 ec11169_2319_1_592 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_770 ec11169_2319_1_316 Bool.true (nat_lit 99999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_770 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_770) (ec11169_2319_1_761 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004)) ec11169_2319_1_1385) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_770 ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_278 ec11169_2319_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_770 ec11169_2319_1_127 ec11169_2319_1_205 (nat_lit 100000) (ec11169_2319_1_759 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004)) ec11169_2319_1_1385)) (ec11169_2319_1_761 ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385 ec11169_2319_1_777) ec11169_2319_1_656))

private theorem ec11169_2319_1_1892 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2319_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec11169_2319_1_214 (ec11169_2319_1_79 sa) (ec11169_2319_1_356 sa) ec11169_2319_1_1889

private theorem ec11169_2319_1_1906 :
    @LT.lt Real Real.instLT ec11169_2319_1_630 ec11169_2319_1_250 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854 (Nat.add ec11169_2319_1_441 ec11169_2319_1_307) ec11169_2319_1_630 ec11169_2319_1_250 (Nat.mul (nat_lit 10) ec11169_2319_1_263) (Nat.mul (nat_lit 7) ec11169_2319_1_202) (ec11169_2319_1_944 ec11169_2319_1_615 ec11169_2319_1_263 (nat_lit 10) (ec11169_2319_1_939 ec11169_2319_1_60 ec11169_2319_1_615 ec11169_2319_1_369 ec11169_2319_1_941)) (ec11169_2319_1_953 ec11169_2319_1_127 ec11169_2319_1_202 (nat_lit 7) (ec11169_2319_1_934 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec11169_2319_1_1515)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_942 ec11169_2319_1_632 ec11169_2319_1_241 ec11169_2319_1_441 ec11169_2319_1_307 (ec11169_2319_1_953 ec11169_2319_1_615 ec11169_2319_1_321 (nat_lit 100) (ec11169_2319_1_934 ec11169_2319_1_60 ec11169_2319_1_615 ec11169_2319_1_369 ec11169_2319_1_941)) (ec11169_2319_1_944 ec11169_2319_1_127 ec11169_2319_1_191 (nat_lit 70) (ec11169_2319_1_939 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec11169_2319_1_1515)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec11169_2319_1_1907 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 (ec11169_2319_1_206 ec11169_2319_1_817 ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_591 (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_919) (ec11169_2319_1_913 ec11169_2319_1_43 ec11169_2319_1_591 ec11169_2319_1_402 ec11169_2319_1_918) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_919 ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_919 ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_919 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_919) (ec11169_2319_1_914 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec11169_2319_1_1501) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_919 ec11169_2319_1_255 ec11169_2319_1_591 ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_919 ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_913 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec11169_2319_1_1501)) (ec11169_2319_1_914 ec11169_2319_1_43 ec11169_2319_1_591 ec11169_2319_1_402 ec11169_2319_1_918) (ec11169_2319_1_617 ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec11169_2319_1_591 ec11169_2319_1_254 ec11169_2319_1_355 ec11169_2319_1_598)).1)))

private theorem ec11169_2319_1_1908 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847 (Nat.add ec11169_2319_1_456 ec11169_2319_1_603) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 (nat_lit 0) (ec11169_2319_1_138 ec11169_2319_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_943) (ec11169_2319_1_937 ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424 ec11169_2319_1_938) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_943 ec11169_2319_1_456 ec11169_2319_1_603 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_943 ec11169_2319_1_336 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_943 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_943) (ec11169_2319_1_932 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec11169_2319_1_1516) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_943 ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_292 ec11169_2319_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_943 ec11169_2319_1_127 ec11169_2319_1_146 (nat_lit 69) (ec11169_2319_1_937 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec11169_2319_1_1516)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_943 ec11169_2319_1_615 ec11169_2319_1_343 (nat_lit 100) (ec11169_2319_1_932 ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424 ec11169_2319_1_938)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec11169_2319_1_1909 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2319_1_66 ec11169_2319_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec11169_2319_1_1912 :
    ∀ (B₀ : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_686 B₀) :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_686 B₀) (ec11169_2319_1_206 (ec11169_2319_1_910 B₀) ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_686 B₀) (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1004 B₀)) (ec11169_2319_1_1010 B₀ ec11169_2319_1_43 (ec11169_2319_1_686 B₀) ec11169_2319_1_402 (ec11169_2319_1_1022 B₀)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1004 B₀) ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1004 B₀) ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1004 B₀) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1004 B₀)) (ec11169_2319_1_1005 B₀ (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1588 B₀)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1004 B₀) ec11169_2319_1_255 (ec11169_2319_1_686 B₀) ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1004 B₀) ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_1010 B₀ (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1588 B₀))) (ec11169_2319_1_1005 B₀ ec11169_2319_1_43 (ec11169_2319_1_686 B₀) ec11169_2319_1_402 (ec11169_2319_1_1022 B₀)) (ec11169_2319_1_715 B₀ ec11169_2319_1_127 (ec11169_2319_1_691 B₀ ec11169_2319_1_254 (ec11169_2319_1_553 B₀) (ec11169_2319_1_695 B₀))).1)))

private theorem ec11169_2319_1_1917 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (ec11169_2319_1_206 (ec11169_2319_1_964 K ec_h0 ec_h1 Q) ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1095 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1102 K ec_h0 ec_h1 Q ec11169_2319_1_43 (ec11169_2319_1_745 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1098 K ec_h0 ec_h1 Q)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1095 K ec_h0 ec_h1 Q) ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1095 K ec_h0 ec_h1 Q) ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1095 K ec_h0 ec_h1 Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1095 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1087 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1650 K ec_h0 ec_h1 Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1095 K ec_h0 ec_h1 Q) ec11169_2319_1_255 (ec11169_2319_1_745 K ec_h0 ec_h1 Q) ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1095 K ec_h0 ec_h1 Q) ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_1102 K ec_h0 ec_h1 Q (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1650 K ec_h0 ec_h1 Q))) (ec11169_2319_1_1087 K ec_h0 ec_h1 Q ec11169_2319_1_43 (ec11169_2319_1_745 K ec_h0 ec_h1 Q) ec11169_2319_1_402 (ec11169_2319_1_1098 K ec_h0 ec_h1 Q)) (ec11169_2319_1_786 K ec_h0 ec_h1 Q ec11169_2319_1_127 (ec11169_2319_1_757 K ec_h0 ec_h1 Q ec11169_2319_1_254 (ec11169_2319_1_604 K ec_h0 ec_h1 Q) (ec11169_2319_1_763 K ec_h0 ec_h1 Q))).1)))

private theorem ec11169_2319_1_1927 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C) (ec11169_2319_1_206 (ec11169_2319_1_1201 sa C) ec11169_2319_1_790 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C) (nat_lit 0) ec11169_2319_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1247 sa C)) (ec11169_2319_1_1253 sa C ec11169_2319_1_43 (ec11169_2319_1_960 sa C) ec11169_2319_1_402 (ec11169_2319_1_1263 sa C)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1247 sa C) ec11169_2319_1_451 ec11169_2319_1_589 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1247 sa C) ec11169_2319_1_273 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1247 sa C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_1247 sa C)) (ec11169_2319_1_1258 sa C (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1749 sa C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1247 sa C) ec11169_2319_1_255 (ec11169_2319_1_960 sa C) ec11169_2319_1_286 ec11169_2319_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_1247 sa C) ec11169_2319_1_127 ec11169_2319_1_186 (nat_lit 1048576) (ec11169_2319_1_1253 sa C (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2319_1_1749 sa C))) (ec11169_2319_1_1258 sa C ec11169_2319_1_43 (ec11169_2319_1_960 sa C) ec11169_2319_1_402 (ec11169_2319_1_1263 sa C)) (ec11169_2319_1_999 sa C ec11169_2319_1_127 (ec11169_2319_1_966 sa C ec11169_2319_1_254 ec11169_2319_1_355 (ec11169_2319_1_1594 sa C))).1)))

private theorem ec11169_2319_1_1929 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 :=
  ec11169_2319_1_129 (ec11169_2319_1_198 ec11169_2319_1_573 ec11169_2319_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_674) (ec11169_2319_1_680 ec11169_2319_1_47 ec11169_2319_1_62 ec11169_2319_1_342 ec11169_2319_1_670) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_674 ec11169_2319_1_454 ec11169_2319_1_580 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_674 ec11169_2319_1_260 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_674 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_674) (ec11169_2319_1_679 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1231) (ec11169_2319_1_208 ec11169_2319_1_816 (Nat.add ec11169_2319_1_510 ec11169_2319_1_611) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_912) (ec11169_2319_1_911 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1502) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_912 ec11169_2319_1_510 ec11169_2319_1_611 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_912 ec11169_2319_1_426 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_912 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 (nat_lit 0) ec11169_2319_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_912) (ec11169_2319_1_917 ec11169_2319_1_40 ec11169_2319_1_615 ec11169_2319_1_272 ec11169_2319_1_908) ec11169_2319_1_1908)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_912 ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_432 ec11169_2319_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_912 ec11169_2319_1_615 ec11169_2319_1_280 (nat_lit 594) (ec11169_2319_1_911 ec11169_2319_1_40 ec11169_2319_1_615 ec11169_2319_1_272 ec11169_2319_1_908)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_912 ec11169_2319_1_64 ec11169_2319_1_174 (nat_lit 256) (ec11169_2319_1_917 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1502)) ec11169_2319_1_457))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_674 ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_290 ec11169_2319_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_674 ec11169_2319_1_64 ec11169_2319_1_196 (nat_lit 5) (ec11169_2319_1_680 (nat_lit 1) ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1231)) (ec11169_2319_1_679 ec11169_2319_1_47 ec11169_2319_1_62 ec11169_2319_1_342 ec11169_2319_1_670) ec11169_2319_1_234)))

private theorem ec11169_2319_1_1932 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1400 sa C

private theorem ec11169_2319_1_1933 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_960 sa C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_960 sa C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_960 sa C)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_999 sa C

private theorem ec11169_2319_1_1934 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_812 B₀) (ec11169_2319_1_894 B₀)) (ec11169_2319_1_87 (ec11169_2319_1_869 K ec_h0 ec_h1 Q) (ec11169_2319_1_940 K ec_h0 ec_h1 Q))) (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_1114 sa C) (ec11169_2319_1_1184 sa C)) ec11169_2319_1_1223)) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ genericMarker.1.2.1.1

private theorem ec11169_2319_1_1935 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_998 sa C

private theorem ec11169_2319_1_1936 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) n x → @LT.lt Real Real.instLT (ec11169_2319_1_960 sa C) x :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1003 sa C

private theorem ec11169_2319_1_1937 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_175 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1404 sa C

private theorem ec11169_2319_1_1938 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @LE.le Real Real.instLE (ec11169_2319_1_688 sa C) (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1591 sa C

private theorem ec11169_2319_1_1939 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1413 sa C

private theorem ec11169_2319_1_1941 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1927 sa C

private theorem ec11169_2319_1_1944 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_1403 sa C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_1403 sa C) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1414 sa C

private theorem ec11169_2319_1_1945 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2319_1_960 sa C) → @LE.le Real Real.instLE y (ec11169_2319_1_960 sa C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_982 sa C

private theorem ec11169_2319_1_1946 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_960 sa C) → @LT.lt Real Real.instLT (ec11169_2319_1_960 sa C) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1001 sa C

private theorem ec11169_2319_1_1947 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) ec11169_2319_1_92 ec11169_2319_1_655 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1788 sa C

private theorem ec11169_2319_1_1948 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) ec11169_2319_1_3 ec11169_2319_1_431 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1824 sa C

private theorem ec11169_2319_1_1949 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_175 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1401 sa C

private theorem ec11169_2319_1_1950 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_1114 sa C) (ec11169_2319_1_1184 sa C)) ec11169_2319_1_1223) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ (ec11169_2319_1_1934 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2

private theorem ec11169_2319_1_1952 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec11169_2319_1_35 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_812 B₀) (ec11169_2319_1_894 B₀)) (ec11169_2319_1_87 (ec11169_2319_1_869 K ec_h0 ec_h1 Q) (ec11169_2319_1_940 K ec_h0 ec_h1 Q))) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ (ec11169_2319_1_1934 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).1

private theorem ec11169_2319_1_1964 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec11169_2319_1_745 K ec_h0 ec_h1 Q) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_791 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1966 :
    ∀ (m n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1931 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LE.le Real Real.instLE (ec11169_2319_1_1931 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec11169_2319_1_1931 m)

private theorem ec11169_2319_1_1974 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1917 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1983 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) n x → @LT.lt Real Real.instLT (ec11169_2319_1_745 K ec_h0 ec_h1 Q) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_789 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1987 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec11169_2319_1_604 K ec_h0 ec_h1 Q) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1438 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1990 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2319_1_745 K ec_h0 ec_h1 Q) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2319_1_745 K ec_h0 ec_h1 Q)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2319_1_745 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_786 K ec_h0 ec_h1 Q

private theorem ec11169_2319_1_1991 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_785 K ec_h0 ec_h1 Q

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

private theorem ec11169_2319_1_2029 :
    ∀ (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i)

private theorem ec11169_2319_1_2034 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2039 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1931 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_1931 m) (ec11169_2319_1_501 C)) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2022 C m).1

private theorem ec11169_2319_1_2041 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec11169_2319_1_2001 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2019 C m).1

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

private theorem ec11169_2319_1_2057 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_545 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1973 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_545 C) → @LT.lt Real Real.instLT (ec11169_2319_1_1973 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_545 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1973 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_545 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec11169_2319_1_1973 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_545 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1973 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_545 C) → @LE.le Real Real.instLE (ec11169_2319_1_1973 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_545 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1973 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_545 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_1973 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_545 C) → @LE.le Real Real.instLE (ec11169_2319_1_545 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1973 m) → @LE.le Real Real.instLE (ec11169_2319_1_1973 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_545 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1973 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_545 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1973 m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_2319_1_545 C) (ec11169_2319_1_1973 m)

private theorem ec11169_2319_1_2060 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec11169_2319_1_2028 m)) (ec11169_2319_1_2028 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec11169_2319_1_2028 m)

private theorem ec11169_2319_1_2063 :
    ∀ (C m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec11169_2319_1_2010 C m) ec11169_2319_1_94)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec11169_2319_1_2010 C m)) ec11169_2319_1_94) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec11169_2319_1_2010 C m) ec11169_2319_1_94

private theorem ec11169_2319_1_2066 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LT.lt Real Real.instLT (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (ec11169_2319_1_2004 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (ec11169_2319_1_67 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2004 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2004 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)

private theorem ec11169_2319_1_2067 :
    ∀ (C m : Nat) (a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) ec11169_2319_1_216) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2319_1_67 C) ec11169_2319_1_216)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C) ec11169_2319_1_216

private theorem ec11169_2319_1_2076 :
    ∀ (C m : Nat), (@LE.le Real Real.instLE (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2319_1_2109 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2004 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_67 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_67 C)) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2066 C m).2.2.2.2.1

private theorem ec11169_2319_1_2118 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2009 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2009 sa i) (ec11169_2319_1_1959 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1959 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2009 sa i) (ec11169_2319_1_1959 m)

private theorem ec11169_2319_1_2123 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ (ec11169_2319_1_2042 sa i).2.2.2.2.2.2.2.2.2.2.1

private theorem ec11169_2319_1_2132 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)

private theorem ec11169_2319_1_2134 :
    ∀ (C m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_2033 C m) ec11169_2319_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_2319_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2033 C m) → @LE.le Real Real.instLE (ec11169_2319_1_2033 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_2033 C m) ec11169_2319_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec11169_2319_1_2033 C m) ec11169_2319_1_94 ((by decide +kernel))).2.2

private theorem ec11169_2319_1_2135 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) ec11169_2319_1_344 (ec11169_2319_1_2104 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)

private theorem ec11169_2319_1_2137 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_344 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)

private theorem ec11169_2319_1_2138 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_344 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)

private theorem ec11169_2319_1_2139 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_2033 C m) ec11169_2319_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_2319_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m))) :=
  fun (C m : Nat) ↦ (ec11169_2319_1_2134 C m).1

private theorem ec11169_2319_1_2140 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2017 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2009 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i)

private theorem ec11169_2319_1_2141 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2131 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2131 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2131 i)

private theorem ec11169_2319_1_2142 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1978 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_37 m) (ec11169_2319_1_1978 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq m (ec11169_2319_1_1961 sa i) a)

private theorem ec11169_2319_1_2143 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2131 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2131 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2131 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2131 i)

private theorem ec11169_2319_1_2144 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2131 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2131 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2131 i)

private theorem ec11169_2319_1_2145 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2007 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2017 sa i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2017 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2017 sa i)

private theorem ec11169_2319_1_2149 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2131 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2131 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2131 i)

private theorem ec11169_2319_1_2153 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2131 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2131 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2131 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2131 i)

private theorem ec11169_2319_1_2154 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1978 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1982 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_1978 sa i) (ec11169_2319_1_1982 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))

private theorem ec11169_2319_1_2157 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_1957 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ (ec11169_2319_1_2042 sa i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_214 (ec11169_2319_1_79 sa) ec11169_2319_1_1889 (ec11169_2319_1_356 sa))

private theorem ec11169_2319_1_2158 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)

private theorem ec11169_2319_1_2163 :
    ∀ (C m : Nat) (z : Real), @Eq Real (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) z → @Eq Real (ec11169_2319_1_2014 C m) z → @Eq Real (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m)

private theorem ec11169_2319_1_2164 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714464768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714464768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_82 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)

private theorem ec11169_2319_1_2165 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714464768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714464768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_82 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)

private theorem ec11169_2319_1_2166 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2062 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2004 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m)

private theorem ec11169_2319_1_2168 :
    ∀ (C m : Nat) (b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_469 C)) b → @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_469 C) → @Eq Real (ec11169_2319_1_2014 C m) b :=
  fun (C m : Nat) ↦ ec11169_2319_1_2008 m (ec11169_2319_1_545 C) (ec11169_2319_1_469 C) (ec11169_2319_1_2014 C m)

private theorem ec11169_2319_1_2169 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2159 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2159 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2159 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2159 C m)

private theorem ec11169_2319_1_2170 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ec11169_2319_1_1029 sa C (ec11169_2319_1_37 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ @id (ec11169_2319_1_1029 sa C (ec11169_2319_1_37 i)) (@ec11169_2319_1_88 (ec11169_2319_1_1114 sa C) (ec11169_2319_1_1184 sa C) i (ec11169_2319_1_1950 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).1)

private theorem ec11169_2319_1_2173 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_203 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)

private theorem ec11169_2319_1_2174 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)

private theorem ec11169_2319_1_2175 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_203 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)

private theorem ec11169_2319_1_2176 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)

private theorem ec11169_2319_1_2178 :
    ∀ (C m : Nat) (c : Real), @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_743 C) → @Eq Real (ec11169_2319_1_2004 m) (ec11169_2319_1_2028 m) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_743 C) (ec11169_2319_1_2028 m)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_545 C) (ec11169_2319_1_2004 m)) c :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2319_1_545 C) (ec11169_2319_1_2004 m) (ec11169_2319_1_743 C) (ec11169_2319_1_2028 m)

private theorem ec11169_2319_1_2179 :
    ∀ (C m : Nat) (c : Real), @Eq Real (ec11169_2319_1_2004 m) (ec11169_2319_1_2028 m) → @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_743 C) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2028 m) (ec11169_2319_1_743 C)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_545 C)) c :=
  fun (C m : Nat) ↦ ec11169_2319_1_2011 m (ec11169_2319_1_545 C) (ec11169_2319_1_2028 m) (ec11169_2319_1_743 C)

private theorem ec11169_2319_1_2181 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2033 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_2033 C m)).2.1 (ec11169_2319_1_2044 C m)

private theorem ec11169_2319_1_2183 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2180 C m)

private theorem ec11169_2319_1_2185 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) ec11169_2319_1_168 (ec11169_2319_1_2160 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)

private theorem ec11169_2319_1_2186 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2180 C m)

private theorem ec11169_2319_1_2187 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_168 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)

private theorem ec11169_2319_1_2188 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_714 B₀ (nat_lit 2) (ec11169_2319_1_37 i) (@id (ec11169_2319_1_725 B₀ (ec11169_2319_1_37 i)) (@ec11169_2319_1_88 (ec11169_2319_1_812 B₀) (ec11169_2319_1_894 B₀) i (ec11169_2319_1_1952 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).1))

private theorem ec11169_2319_1_2189 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) → @LE.le Real Real.instLE (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2062 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i)

private theorem ec11169_2319_1_2190 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2180 C m)

private theorem ec11169_2319_1_2191 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_168 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)

private theorem ec11169_2319_1_2192 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2180 C m)

private theorem ec11169_2319_1_2193 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)

private theorem ec11169_2319_1_2194 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2180 C m)

private theorem ec11169_2319_1_2195 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2184 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2184 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2184 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2184 i)

private theorem ec11169_2319_1_2197 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2184 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2184 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2184 i)

private theorem ec11169_2319_1_2200 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_347 (ec11169_2319_1_2198 C m)

private theorem ec11169_2319_1_2202 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_285 (ec11169_2319_1_2198 C m)

private theorem ec11169_2319_1_2203 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) d t :=
  fun (C m : Nat) ↦ ec11169_2319_1_268 (ec11169_2319_1_2198 C m)

private theorem ec11169_2319_1_2209 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_297 (ec11169_2319_1_2198 C m)

private theorem ec11169_2319_1_2210 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2017 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2007 sa i) (ec11169_2319_1_2020 sa i)

private theorem ec11169_2319_1_2214 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_258 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2215 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_282 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2217 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2184 i) ec11169_2319_1_127 ec11169_2319_1_266 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2184 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_266) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2184 i) ec11169_2319_1_127 ec11169_2319_1_266

private theorem ec11169_2319_1_2220 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_177 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_274 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2221 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_323 (ec11169_2319_1_2204 sa i)

private theorem ec11169_2319_1_2222 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2319_1_2001 C m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2001 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m)) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_2319_1_2001 C m) (ec11169_2319_1_2033 C m) (ec11169_2319_1_2021 C m)

private theorem ec11169_2319_1_2224 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790694662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790694662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)

private theorem ec11169_2319_1_2228 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1935 sa C (nat_lit 2) (ec11169_2319_1_37 i) (ec11169_2319_1_2170 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2229 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790694662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790694662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_170 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)

private theorem ec11169_2319_1_2230 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2218 sa i)

private theorem ec11169_2319_1_2231 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2218 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2218 sa i)

private theorem ec11169_2319_1_2232 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790694662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790694662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_170 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)

private theorem ec11169_2319_1_2234 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) ec11169_2319_1_170 (ec11169_2319_1_2199 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)

private theorem ec11169_2319_1_2239 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2225 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2225 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2225 i)

private theorem ec11169_2319_1_2242 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2225 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2225 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2225 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2225 i)

private theorem ec11169_2319_1_2244 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_285 (ec11169_2319_1_2240 C m)

private theorem ec11169_2319_1_2245 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_347 (ec11169_2319_1_2240 C m)

private theorem ec11169_2319_1_2246 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_2001 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_2001 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_2033 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2019 C m).2

private theorem ec11169_2319_1_2247 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_297 (ec11169_2319_1_2240 C m)

private theorem ec11169_2319_1_2248 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) d t :=
  fun (C m : Nat) ↦ ec11169_2319_1_268 (ec11169_2319_1_2240 C m)

private theorem ec11169_2319_1_2249 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2225 i) ec11169_2319_1_127 ec11169_2319_1_259 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2225 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_259) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2225 i) ec11169_2319_1_127 ec11169_2319_1_259

private theorem ec11169_2319_1_2251 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_714 B₀ (nat_lit 1) (ec11169_2319_1_1957 i) (ec11169_2319_1_2188 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2253 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)

private theorem ec11169_2319_1_2254 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @LE.le Real Real.instLE (ec11169_2319_1_2009 sa i) (ec11169_2319_1_1959 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_1959 m) (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2142 sa i m a)

private theorem ec11169_2319_1_2255 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_829 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_520 ec11169_2319_1_829) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2230 sa i ec11169_2319_1_520 ec11169_2319_1_829 Bool.false Bool.false

private theorem ec11169_2319_1_2257 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_157 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)

private theorem ec11169_2319_1_2259 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_470 ec11169_2319_1_1047) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2230 sa i ec11169_2319_1_470 ec11169_2319_1_1047 Bool.true Bool.false

private theorem ec11169_2319_1_2260 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)

private theorem ec11169_2319_1_2262 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_194 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)

private theorem ec11169_2319_1_2263 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_157 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)

private theorem ec11169_2319_1_2264 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)

private theorem ec11169_2319_1_2265 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_194 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)

private theorem ec11169_2319_1_2266 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)

private theorem ec11169_2319_1_2269 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2267 C m)

private theorem ec11169_2319_1_2270 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2267 C m)

private theorem ec11169_2319_1_2271 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2261 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2261 C m)

private theorem ec11169_2319_1_2272 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2267 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2267 C m)

private theorem ec11169_2319_1_2274 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2261 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2261 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2261 C m)

private theorem ec11169_2319_1_2277 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2261 C m)

private theorem ec11169_2319_1_2278 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2009 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_1959 m) (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2142 sa i m a)

private theorem ec11169_2319_1_2279 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2261 C m)

private theorem ec11169_2319_1_2284 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) ec11169_2319_1_127 ec11169_2319_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_324) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2277 C m ec11169_2319_1_127 ec11169_2319_1_324

private theorem ec11169_2319_1_2285 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2154 sa i)

private theorem ec11169_2319_1_2287 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2080 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2075 C m)) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2080 C m) (ec11169_2319_1_2075 C m) (ec11169_2319_1_2063 C m)

private theorem ec11169_2319_1_2288 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)

private theorem ec11169_2319_1_2289 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)

private theorem ec11169_2319_1_2291 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_311 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)

private theorem ec11169_2319_1_2292 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_156 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)

private theorem ec11169_2319_1_2293 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)

private theorem ec11169_2319_1_2294 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_152 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)

private theorem ec11169_2319_1_2295 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)

private theorem ec11169_2319_1_2296 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)

private theorem ec11169_2319_1_2297 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1935 sa C (nat_lit 1) (ec11169_2319_1_1957 i) (ec11169_2319_1_2228 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2298 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_156 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)

private theorem ec11169_2319_1_2299 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)

private theorem ec11169_2319_1_2300 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_311 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)

private theorem ec11169_2319_1_2302 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1991 K ec_h0 ec_h1 Q (nat_lit 2) (ec11169_2319_1_37 i) (@id (ec11169_2319_1_802 K ec_h0 ec_h1 Q (ec11169_2319_1_37 i)) (@ec11169_2319_1_88 (ec11169_2319_1_869 K ec_h0 ec_h1 Q) (ec11169_2319_1_940 K ec_h0 ec_h1 Q) i (ec11169_2319_1_1952 K ec_h0 ec_h1 Q sa C B₀ i genericMarker).2))

private theorem ec11169_2319_1_2307 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_152 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)

private theorem ec11169_2319_1_2309 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2303 C m)

private theorem ec11169_2319_1_2311 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2290 C m)

private theorem ec11169_2319_1_2312 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2308 C m)

private theorem ec11169_2319_1_2314 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_68 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)

private theorem ec11169_2319_1_2316 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2290 C m)

private theorem ec11169_2319_1_2317 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)

private theorem ec11169_2319_1_2318 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2290 C m)

private theorem ec11169_2319_1_2319 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2303 C m)

private theorem ec11169_2319_1_2320 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_68 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)

private theorem ec11169_2319_1_2321 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2290 C m)

private theorem ec11169_2319_1_2322 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2290 C m)

private theorem ec11169_2319_1_2323 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2308 C m)

private theorem ec11169_2319_1_2326 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) ec11169_2319_1_127 ec11169_2319_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_376) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2322 C m ec11169_2319_1_127 ec11169_2319_1_376

private theorem ec11169_2319_1_2327 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_200 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)

private theorem ec11169_2319_1_2328 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)

private theorem ec11169_2319_1_2329 :
    ∀ (C m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (ec11169_2319_1_469 C)) (ec11169_2319_1_2171 C m) → @Eq Real (ec11169_2319_1_545 C) (ec11169_2319_1_469 C) → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2168 C m (ec11169_2319_1_2171 C m)

private theorem ec11169_2319_1_2332 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_200 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)

private theorem ec11169_2319_1_2333 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)

private theorem ec11169_2319_1_2336 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2330 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2330 C m)

private theorem ec11169_2319_1_2337 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2330 C m)

private theorem ec11169_2319_1_2339 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) ec11169_2319_1_127 ec11169_2319_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_277) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2330 C m) ec11169_2319_1_127 ec11169_2319_1_277

private theorem ec11169_2319_1_2342 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) ec11169_2319_1_182 ec11169_2319_1_1075 :=
  fun (i : Nat) ↦ ec11169_2319_1_2132 i ec11169_2319_1_182 (ec11169_2319_1_2040 i) ec11169_2319_1_1075 (ec11169_2319_1_2135 i)

private theorem ec11169_2319_1_2345 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT (ec11169_2319_1_960 sa C) (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1936 sa C (nat_lit 1) (ec11169_2319_1_2005 i) (ec11169_2319_1_2297 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2346 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1946 sa C (ec11169_2319_1_1957 i) (ec11169_2319_1_1941 sa C) (ec11169_2319_1_1936 sa C (nat_lit 2) (ec11169_2319_1_1957 i) (ec11169_2319_1_2228 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_2348 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1991 K ec_h0 ec_h1 Q (nat_lit 1) (ec11169_2319_1_1957 i) (ec11169_2319_1_2302 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2354 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → @LE.le Real Real.instLE (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2004 m) (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2278 sa i m a)

private theorem ec11169_2319_1_2356 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) ec11169_2319_1_44 ec11169_2319_1_361 :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) ec11169_2319_1_44 (ec11169_2319_1_2072 C m) ec11169_2319_1_361 (ec11169_2319_1_2158 C m)

private theorem ec11169_2319_1_2357 :
    ∀ (C m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_2004 m) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2319_1_67 C) ec11169_2319_1_216)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2067 C m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec11169_2319_1_2045 C m)) (ec11169_2319_1_2052 m)

private theorem ec11169_2319_1_2360 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) (ec11169_2319_1_2346 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2365 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2157 sa i (ec11169_2319_1_713 B₀ (ec11169_2319_1_1957 i) (ec11169_2319_1_1912 B₀) (ec11169_2319_1_710 B₀ (nat_lit 2) (ec11169_2319_1_1957 i) (ec11169_2319_1_2188 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2367 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) ec11169_2319_1_89 ec11169_2319_1_849 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2176 C m ec11169_2319_1_89 (ec11169_2319_1_2102 C m) ec11169_2319_1_849 (ec11169_2319_1_2174 C m)

private theorem ec11169_2319_1_2370 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_1946 sa C (ec11169_2319_1_2005 i) (ec11169_2319_1_1941 sa C) (ec11169_2319_1_2345 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2371 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_713 B₀ (ec11169_2319_1_2005 i) (ec11169_2319_1_1912 B₀) (ec11169_2319_1_710 B₀ (nat_lit 1) (ec11169_2319_1_2005 i) (ec11169_2319_1_2251 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2373 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) ec11169_2319_1_71 (ec11169_2319_1_2031 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_2193 i ec11169_2319_1_71 (ec11169_2319_1_2005 i) (ec11169_2319_1_2031 i) (ec11169_2319_1_2185 i)

private theorem ec11169_2319_1_2374 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2096 C m) (ec11169_2319_1_2093 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec11169_2319_1_2096 C m) (ec11169_2319_1_2093 C m) (ec11169_2319_1_2287 C m)

private theorem ec11169_2319_1_2375 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) ec11169_2319_1_69 ec11169_2319_1_654 :=
  fun (i : Nat) ↦ ec11169_2319_1_2132 i ec11169_2319_1_69 ec11169_2319_1_615 ec11169_2319_1_654 (ec11169_2319_1_2342 i)

private theorem ec11169_2319_1_2384 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_2370 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2386 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2365 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2388 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) ec11169_2319_1_77 (ec11169_2319_1_2079 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2203 C m ec11169_2319_1_77 (ec11169_2319_1_2072 C m) (ec11169_2319_1_2079 C m) (ec11169_2319_1_2202 C m)

private theorem ec11169_2319_1_2389 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m)) (ec11169_2319_1_2072 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 ec11169_2319_1_77) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2209 C m ec11169_2319_1_77 (ec11169_2319_1_2072 C m) (ec11169_2319_1_2079 C m) (ec11169_2319_1_2202 C m)

private theorem ec11169_2319_1_2395 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) ec11169_2319_1_76 (ec11169_2319_1_2081 i) :=
  fun (i : Nat) ↦ ec11169_2319_1_2224 i ec11169_2319_1_76 (ec11169_2319_1_2040 i) (ec11169_2319_1_2081 i) (ec11169_2319_1_2234 i)

private theorem ec11169_2319_1_2396 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_82 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2165 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431613714464768)) (ec11169_2319_1_2356 C m)

private theorem ec11169_2319_1_2401 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) ec11169_2319_1_100 (ec11169_2319_1_2133 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2221 sa i ec11169_2319_1_100 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i) (ec11169_2319_1_2214 sa i)

private theorem ec11169_2319_1_2406 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2157 sa i (ec11169_2319_1_2346 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_2408 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2157 sa i (ec11169_2319_1_1964 K ec_h0 ec_h1 Q (ec11169_2319_1_1957 i) (ec11169_2319_1_1974 K ec_h0 ec_h1 Q) (ec11169_2319_1_1983 K ec_h0 ec_h1 Q (nat_lit 2) (ec11169_2319_1_1957 i) (ec11169_2319_1_2302 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2410 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) ec11169_2319_1_51 ec11169_2319_1_401 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2176 C m ec11169_2319_1_51 ec11169_2319_1_615 ec11169_2319_1_401 (ec11169_2319_1_2367 C m)

private theorem ec11169_2319_1_2416 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) ec11169_2319_1_5 ec11169_2319_1_374 :=
  fun (i : Nat) ↦ ec11169_2319_1_2132 i ec11169_2319_1_5 ec11169_2319_1_227 ec11169_2319_1_374 (ec11169_2319_1_2375 i)

private theorem ec11169_2319_1_2418 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) ec11169_2319_1_77 (ec11169_2319_1_2097 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2248 C m ec11169_2319_1_77 (ec11169_2319_1_2102 C m) (ec11169_2319_1_2097 C m) (ec11169_2319_1_2244 C m)

private theorem ec11169_2319_1_2420 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m)) (ec11169_2319_1_2102 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 ec11169_2319_1_77) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2247 C m ec11169_2319_1_77 (ec11169_2319_1_2102 C m) (ec11169_2319_1_2097 C m) (ec11169_2319_1_2244 C m)

private theorem ec11169_2319_1_2422 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2029 i (ec11169_2319_1_1964 K ec_h0 ec_h1 Q (ec11169_2319_1_2005 i) (ec11169_2319_1_1974 K ec_h0 ec_h1 Q) (ec11169_2319_1_1983 K ec_h0 ec_h1 Q (nat_lit 1) (ec11169_2319_1_2005 i) (ec11169_2319_1_2348 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2427 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) ec11169_2319_1_106 (ec11169_2319_1_2094 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2253 C m ec11169_2319_1_106 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2094 C m) (ec11169_2319_1_2266 C m)

private theorem ec11169_2319_1_2429 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) ec11169_2319_1_109 (ec11169_2319_1_2100 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2264 C m ec11169_2319_1_109 (ec11169_2319_1_2072 C m) (ec11169_2319_1_2100 C m) (ec11169_2319_1_2260 C m)

private theorem ec11169_2319_1_2430 :
    ∀ (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_515 d) :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)

private theorem ec11169_2319_1_2431 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)

private theorem ec11169_2319_1_2432 :
    ∀ (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_515 d) :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)

private theorem ec11169_2319_1_2434 :
    ∀ (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) d t :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)

private theorem ec11169_2319_1_2436 :
    ∀ (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2433 C i m)

private theorem ec11169_2319_1_2437 :
    ∀ (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2433 C i m)

private theorem ec11169_2319_1_2438 :
    ∀ (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.add k l) Bool.true :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2433 C i m)

private theorem ec11169_2319_1_2439 :
    ∀ (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.add k l) Bool.false :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_2433 C i m)

private theorem ec11169_2319_1_2440 :
    ∀ (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2433 C i m)

private theorem ec11169_2319_1_2441 :
    ∀ (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.add k l) (Bool.or s t) :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2433 C i m)

private theorem ec11169_2319_1_2442 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) ec11169_2319_1_39 ec11169_2319_1_382 :=
  fun (i : Nat) ↦ ec11169_2319_1_2193 i ec11169_2319_1_39 (ec11169_2319_1_1957 i) ec11169_2319_1_382 (ec11169_2319_1_2373 i)

private theorem ec11169_2319_1_2448 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2123 sa i (ec11169_2319_1_2408 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_2458 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) ec11169_2319_1_114 (ec11169_2319_1_2146 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2288 C m ec11169_2319_1_114 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2146 C m) (ec11169_2319_1_2289 C m)

private theorem ec11169_2319_1_2459 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) ec11169_2319_1_74 (ec11169_2319_1_2147 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2295 C m ec11169_2319_1_74 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2147 C m) (ec11169_2319_1_2296 C m)

private theorem ec11169_2319_1_2460 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_193 (ec11169_2319_1_2128 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2299 C m ec11169_2319_1_193 (ec11169_2319_1_2102 C m) (ec11169_2319_1_2128 C m) (ec11169_2319_1_2293 C m)

private theorem ec11169_2319_1_2461 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2009 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2007 sa i)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2007 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2007 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2009 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec11169_2319_1_2009 sa i) (ec11169_2319_1_2017 sa i) (ec11169_2319_1_2154 sa i))) (ec11169_2319_1_2020 sa i))

private theorem ec11169_2319_1_2465 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) ec11169_2319_1_23 (ec11169_2319_1_2167 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) ec11169_2319_1_23 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2167 C m) (ec11169_2319_1_2317 C m)

private theorem ec11169_2319_1_2467 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_344 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec11169_2319_1_2138 i (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194304002640)) (ec11169_2319_1_2416 i)

private theorem ec11169_2319_1_2471 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_203 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2175 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667785320)) (ec11169_2319_1_2410 C m)

private theorem ec11169_2319_1_2472 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) ec11169_2319_1_25 ec11169_2319_1_393 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2203 C m ec11169_2319_1_25 (ec11169_2319_1_2033 C m) ec11169_2319_1_393 (ec11169_2319_1_2388 C m)

private theorem ec11169_2319_1_2474 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) ec11169_2319_1_46 ec11169_2319_1_387 :=
  fun (i : Nat) ↦ ec11169_2319_1_2224 i ec11169_2319_1_46 (ec11169_2319_1_2005 i) ec11169_2319_1_387 (ec11169_2319_1_2395 i)

private theorem ec11169_2319_1_2481 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) ec11169_2319_1_91 (ec11169_2319_1_2151 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2333 C m ec11169_2319_1_91 (ec11169_2319_1_2127 C m) (ec11169_2319_1_2151 C m) (ec11169_2319_1_2328 C m)

private theorem ec11169_2319_1_2483 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_168 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec11169_2319_1_2187 i (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec11169_2319_1_2442 i)

private theorem ec11169_2319_1_2485 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i) ec11169_2319_1_16 (ec11169_2319_1_2092 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2221 sa i ec11169_2319_1_16 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2401 sa i)

private theorem ec11169_2319_1_2491 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2461 sa i)

private theorem ec11169_2319_1_2496 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) ec11169_2319_1_25 ec11169_2319_1_684 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2248 C m ec11169_2319_1_25 (ec11169_2319_1_2071 C m) ec11169_2319_1_684 (ec11169_2319_1_2418 C m)

private theorem ec11169_2319_1_2502 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) ec11169_2319_1_52 ec11169_2319_1_406 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2253 C m ec11169_2319_1_52 (ec11169_2319_1_2033 C m) ec11169_2319_1_406 (ec11169_2319_1_2427 C m)

private theorem ec11169_2319_1_2503 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) ec11169_2319_1_9 ec11169_2319_1_440 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2264 C m ec11169_2319_1_9 (ec11169_2319_1_2033 C m) ec11169_2319_1_440 (ec11169_2319_1_2429 C m)

private theorem ec11169_2319_1_2505 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)

private theorem ec11169_2319_1_2506 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_736 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)

private theorem ec11169_2319_1_2507 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)

private theorem ec11169_2319_1_2508 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)

private theorem ec11169_2319_1_2510 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2511 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2512 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2513 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2514 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2515 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2516 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2517 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2504 sa C i m)

private theorem ec11169_2319_1_2518 :
    ∀ (m : Nat), @Eq Real (ec11169_2319_1_2026 m) (ec11169_2319_1_2037 m) :=
  fun (m : Nat) ↦ ec11169_2319_1_2008 m ec11169_2319_1_216 ec11169_2319_1_237 (ec11169_2319_1_2026 m) (ec11169_2319_1_2037 m) (ec11169_2319_1_2052 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec11169_2319_1_2004 m) (nat_lit 5) ec11169_2319_1_127 (ec11169_2319_1_2004 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2319_1_2028 m) (ec11169_2319_1_2004 m) (ec11169_2319_1_2028 m) (ec11169_2319_1_2011 m ec11169_2319_1_127 (ec11169_2319_1_2028 m) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2016 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec11169_2319_1_127) (ec11169_2319_1_2051 m)) (ec11169_2319_1_2016 m))) ec11169_2319_1_653

private theorem ec11169_2319_1_2519 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_127 ec11169_2319_1_769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_769) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2512 sa C i m ec11169_2319_1_127 ec11169_2319_1_769

private theorem ec11169_2319_1_2521 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_615 ec11169_2319_1_844 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_615) (Nat.mul n ec11169_2319_1_844) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2512 sa C i m ec11169_2319_1_615 ec11169_2319_1_844

private theorem ec11169_2319_1_2524 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add (nat_lit 0) ec11169_2319_1_489) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2218 sa i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2005 i) (nat_lit 0) ec11169_2319_1_489 (ec11169_2319_1_2231 sa i) (ec11169_2319_1_2215 sa i ec11169_2319_1_100 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i) (ec11169_2319_1_2214 sa i))

private theorem ec11169_2319_1_2527 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_170 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec11169_2319_1_2229 i (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27487790694662148)) (ec11169_2319_1_2474 i)

private theorem ec11169_2319_1_2536 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_107 ec11169_2319_1_840 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2299 C m ec11169_2319_1_107 (ec11169_2319_1_2071 C m) ec11169_2319_1_840 (ec11169_2319_1_2460 C m)

private theorem ec11169_2319_1_2537 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) ec11169_2319_1_6 ec11169_2319_1_425 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2295 C m ec11169_2319_1_6 (ec11169_2319_1_2093 C m) ec11169_2319_1_425 (ec11169_2319_1_2459 C m)

private theorem ec11169_2319_1_2538 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) ec11169_2319_1_26 ec11169_2319_1_430 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2288 C m ec11169_2319_1_26 (ec11169_2319_1_2093 C m) ec11169_2319_1_430 (ec11169_2319_1_2458 C m)

private theorem ec11169_2319_1_2546 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_969 (ec11169_2319_1_2545 sa C B₀ i m)

private theorem ec11169_2319_1_2547 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) d t :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_981 (ec11169_2319_1_2545 sa C B₀ i m)

private theorem ec11169_2319_1_2550 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_994 (ec11169_2319_1_2545 sa C B₀ i m)

private theorem ec11169_2319_1_2551 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_991 (ec11169_2319_1_2545 sa C B₀ i m)

private theorem ec11169_2319_1_2552 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2553 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2554 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2555 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2556 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2557 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add k l) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2558 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2559 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2560 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2561 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2549 sa C B₀ i m)

private theorem ec11169_2319_1_2562 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_157 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2263 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431613714465768)) (ec11169_2319_1_2503 C m)

private theorem ec11169_2319_1_2563 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_194 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2262 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431614271521268)) (ec11169_2319_1_2502 C m)

private theorem ec11169_2319_1_2564 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_977 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_977) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2559 sa C B₀ i m ec11169_2319_1_127 ec11169_2319_1_977

private theorem ec11169_2319_1_2567 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_991 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2568 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_994 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2569 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_969 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2570 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_981 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2571 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) ec11169_2319_1_19 ec11169_2319_1_427 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2333 C m ec11169_2319_1_19 (ec11169_2319_1_2093 C m) ec11169_2319_1_427 (ec11169_2319_1_2481 C m)

private theorem ec11169_2319_1_2573 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2574 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2575 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2576 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2577 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2578 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2579 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2580 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2581 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2582 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2586 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) ec11169_2319_1_977 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127)) (Nat.mul n ec11169_2319_1_977) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_127 ec11169_2319_1_977

private theorem ec11169_2319_1_2589 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_150 sa) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add (nat_lit 0) ec11169_2319_1_416) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_2218 sa i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_150 sa) (nat_lit 0) ec11169_2319_1_416 (ec11169_2319_1_2231 sa i) (ec11169_2319_1_2215 sa i ec11169_2319_1_16 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2401 sa i))

private theorem ec11169_2319_1_2604 :
    ∀ (C m : Nat), @Eq Real (ec11169_2319_1_2018 m (ec11169_2319_1_545 C)) (ec11169_2319_1_2014 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2163 C m (ec11169_2319_1_2082 C m) (ec11169_2319_1_2179 C m (ec11169_2319_1_2082 C m) (ec11169_2319_1_2016 m) (ec11169_2319_1_555 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec11169_2319_1_545 C) (ec11169_2319_1_2028 m) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2051 m))) (ec11169_2319_1_2178 C m (ec11169_2319_1_2082 C m) (ec11169_2319_1_555 C) (ec11169_2319_1_2016 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec11169_2319_1_545 C) ec11169_2319_1_127 (ec11169_2319_1_2028 m) (ec11169_2319_1_2028 m) (ec11169_2319_1_2060 m)))

private theorem ec11169_2319_1_2622 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_45 ec11169_2319_1_407 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2299 C m ec11169_2319_1_45 ec11169_2319_1_615 ec11169_2319_1_407 (ec11169_2319_1_2536 C m)

private theorem ec11169_2319_1_2649 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_200 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2332 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439850673320755204)) (ec11169_2319_1_2571 C m)

private theorem ec11169_2319_1_2684 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_311 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2300 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463640)) (ec11169_2319_1_2622 C m)

private theorem ec11169_2319_1_2685 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177 (ec11169_2319_1_2204 sa i)) (ec11169_2319_1_507 ec11169_2319_1_1047) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_325 (ec11169_2319_1_2204 sa i) (ec11169_2319_1_507 ec11169_2319_1_1047) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) (nat_lit 0) ec11169_2319_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_2218 sa i)) (ec11169_2319_1_2220 sa i (nat_lit 1) (ec11169_2319_1_2056 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_2485 sa i)) (nat_lit 0) ((by decide +kernel))

private theorem ec11169_2319_1_2686 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT ec11169_2319_1_240 (ec11169_2319_1_2040 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec11169_2319_1_240 (ec11169_2319_1_1940 sa C) (ec11169_2319_1_2040 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C) (Nat.add ec11169_2319_1_685 ec11169_2319_1_704) ec11169_2319_1_240 (ec11169_2319_1_1940 sa C) (Nat.mul (nat_lit 104857600000) ec11169_2319_1_276) (ec11169_2319_1_220 ec11169_2319_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_1942 sa C) ec11169_2319_1_127 ec11169_2319_1_276 (nat_lit 104857600000) (ec11169_2319_1_1937 sa C (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419434594308)) (ec11169_2319_1_1948 sa C))) (ec11169_2319_1_1949 sa C ec11169_2319_1_92 (ec11169_2319_1_1940 sa C) ec11169_2319_1_655 (ec11169_2319_1_1932 sa C)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_1942 sa C) ec11169_2319_1_685 ec11169_2319_1_704 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_1942 sa C) ec11169_2319_1_636 Bool.false (nat_lit 1048575) (ec11169_2319_1_1944 sa C ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_403 ec11169_2319_1_380 (ec11169_2319_1_1939 sa C ec11169_2319_1_127 ec11169_2319_1_298 (nat_lit 100000) (ec11169_2319_1_1949 sa C (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419434594308)) (ec11169_2319_1_1948 sa C))) (ec11169_2319_1_1937 sa C ec11169_2319_1_3 ec11169_2319_1_214 ec11169_2319_1_431 (ec11169_2319_1_1947 sa C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2319_1_214 ec11169_2319_1_247 ec11169_2319_1_656))) (ec11169_2319_1_1944 sa C ec11169_2319_1_353 (ec11169_2319_1_1940 sa C) ec11169_2319_1_467 ec11169_2319_1_487 (ec11169_2319_1_1939 sa C ec11169_2319_1_214 ec11169_2319_1_438 (nat_lit 1048576) (ec11169_2319_1_1949 sa C ec11169_2319_1_3 ec11169_2319_1_214 ec11169_2319_1_431 (ec11169_2319_1_1947 sa C))) (ec11169_2319_1_1937 sa C ec11169_2319_1_92 (ec11169_2319_1_1940 sa C) ec11169_2319_1_655 (ec11169_2319_1_1932 sa C)) (ec11169_2319_1_1933 sa C ec11169_2319_1_214 (ec11169_2319_1_1945 sa C ec11169_2319_1_254 ec11169_2319_1_355 (ec11169_2319_1_1594 sa C))).1))) (ec11169_2319_1_1936 sa C (nat_lit 0) (ec11169_2319_1_2040 i) (ec11169_2319_1_1935 sa C (nat_lit 0) (ec11169_2319_1_2005 i) (ec11169_2319_1_2297 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2687 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_466 (ec11169_2319_1_2399 C i m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2434 C i m ec11169_2319_1_466 (ec11169_2319_1_2005 i) (ec11169_2319_1_2399 C i m) (ec11169_2319_1_2431 C i m)

private theorem ec11169_2319_1_2688 :
    ∀ (C m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2329 C m (ec11169_2319_1_2604 C m) (ec11169_2319_1_2357 C m) (ec11169_2319_1_171 C)

private theorem ec11169_2319_1_2689 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_470 ec11169_2319_1_1047) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2259 sa i (ec11169_2319_1_2589 sa i (ec11169_2319_1_578 sa (ec11169_2319_1_540 (ec11169_2319_1_320 ec11169_2319_1_742 (Nat.add ec11169_2319_1_506 ec11169_2319_1_1052) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 (nat_lit 0) ec11169_2319_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_871) (ec11169_2319_1_857 ec11169_2319_1_102 ec11169_2319_1_65 ec11169_2319_1_565 ec11169_2319_1_864) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_884 ec11169_2319_1_506 ec11169_2319_1_1052 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_871 ec11169_2319_1_391 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_871 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 (nat_lit 0) ec11169_2319_1_262 ec11169_2319_1_888 (ec11169_2319_1_861 (nat_lit 1) ec11169_2319_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1667) ec11169_2319_1_1909)) (ec11169_2319_1_884 ec11169_2319_1_490 ec11169_2319_1_846 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_871 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_388 ec11169_2319_1_888 (ec11169_2319_1_861 ec11169_2319_1_28 ec11169_2319_1_62 ec11169_2319_1_319 ec11169_2319_1_1465) ec11169_2319_1_1929) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_871 ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_643 ec11169_2319_1_496 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec11169_2319_1_871 ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_390 ec11169_2319_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_871 ec11169_2319_1_66 ec11169_2319_1_313 (nat_lit 5) (ec11169_2319_1_857 (nat_lit 1) ec11169_2319_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1667)) (ec11169_2319_1_857 ec11169_2319_1_28 ec11169_2319_1_62 ec11169_2319_1_319 ec11169_2319_1_1465)) (ec11169_2319_1_861 ec11169_2319_1_102 ec11169_2319_1_65 ec11169_2319_1_565 ec11169_2319_1_864) ec11169_2319_1_450)))) ec11169_2319_1_814) (ec11169_2319_1_1892 sa)))

private theorem ec11169_2319_1_2690 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_690 (ec11169_2319_1_2482 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_690 (ec11169_2319_1_2048 C m) (ec11169_2319_1_2482 sa C i m) (ec11169_2319_1_2508 sa C i m)

private theorem ec11169_2319_1_2691 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_381 (ec11169_2319_1_2383 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2434 C i m ec11169_2319_1_381 (ec11169_2319_1_1957 i) (ec11169_2319_1_2383 C m) (ec11169_2319_1_2687 C i m)

private theorem ec11169_2319_1_2692 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), @Eq Real (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2061 sa i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_664 ec11169_2319_1_296) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_2218 sa i) (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_664 ec11169_2319_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_2218 sa i) (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_408 ec11169_2319_1_477 (ec11169_2319_1_2220 sa i ec11169_2319_1_16 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i) (ec11169_2319_1_2401 sa i)) (ec11169_2319_1_2220 sa i ec11169_2319_1_100 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i) (ec11169_2319_1_2214 sa i))) (ec11169_2319_1_2215 sa i (nat_lit 1) (ec11169_2319_1_2056 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_2485 sa i))

private theorem ec11169_2319_1_2693 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) ec11169_2319_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2218 sa i) (Nat.add ec11169_2319_1_470 ec11169_2319_1_1047) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2259 sa i (ec11169_2319_1_2589 sa i (ec11169_2319_1_578 sa (ec11169_2319_1_540 (ec11169_2319_1_320 ec11169_2319_1_737 (Nat.add ec11169_2319_1_567 ec11169_2319_1_1006) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_65 (nat_lit 0) ec11169_2319_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_862) (ec11169_2319_1_868 ec11169_2319_1_28 ec11169_2319_1_65 ec11169_2319_1_265 ec11169_2319_1_1466) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_883 ec11169_2319_1_567 ec11169_2319_1_1006 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_862 ec11169_2319_1_529 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_862 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_66 (nat_lit 0) ec11169_2319_1_496 ec11169_2319_1_873 (ec11169_2319_1_870 ec11169_2319_1_102 ec11169_2319_1_66 ec11169_2319_1_570 ec11169_2319_1_865) ec11169_2319_1_1909)) (ec11169_2319_1_883 ec11169_2319_1_391 ec11169_2319_1_845 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_862 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_262 ec11169_2319_1_873 (ec11169_2319_1_870 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1668) (ec11169_2319_1_129 (ec11169_2319_1_198 ec11169_2319_1_574 (Nat.add ec11169_2319_1_505 ec11169_2319_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_62 (nat_lit 0) ec11169_2319_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_678) (ec11169_2319_1_668 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1232) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_678 ec11169_2319_1_505 ec11169_2319_1_587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_678 ec11169_2319_1_362 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_678 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_678) (ec11169_2319_1_683 ec11169_2319_1_47 ec11169_2319_1_64 ec11169_2319_1_267 ec11169_2319_1_657) (ec11169_2319_1_208 ec11169_2319_1_827 (Nat.add ec11169_2319_1_448 ec11169_2319_1_614) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_64 (nat_lit 0) ec11169_2319_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_916) (ec11169_2319_1_906 ec11169_2319_1_40 ec11169_2319_1_64 ec11169_2319_1_687 ec11169_2319_1_907) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_916 ec11169_2319_1_448 ec11169_2319_1_614 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_916 ec11169_2319_1_337 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_916 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_615 (nat_lit 0) ec11169_2319_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_916) (ec11169_2319_1_909 (nat_lit 1) ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1500) ec11169_2319_1_1908)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2319_1_916 ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_261 ec11169_2319_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_916 ec11169_2319_1_615 ec11169_2319_1_199 (nat_lit 594) (ec11169_2319_1_906 (nat_lit 1) ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec11169_2319_1_1500)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2319_1_916 ec11169_2319_1_64 ec11169_2319_1_293 (nat_lit 256) (ec11169_2319_1_909 ec11169_2319_1_40 ec11169_2319_1_64 ec11169_2319_1_687 ec11169_2319_1_907)) ec11169_2319_1_457))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_678 ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_433 ec11169_2319_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_678 ec11169_2319_1_64 ec11169_2319_1_269 (nat_lit 5) (ec11169_2319_1_668 ec11169_2319_1_47 ec11169_2319_1_64 ec11169_2319_1_267 ec11169_2319_1_657)) (ec11169_2319_1_683 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1232) ec11169_2319_1_234))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_862 ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_682 ec11169_2319_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec11169_2319_1_862 ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_525 ec11169_2319_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_862 ec11169_2319_1_66 ec11169_2319_1_472 (nat_lit 5) (ec11169_2319_1_868 ec11169_2319_1_102 ec11169_2319_1_66 ec11169_2319_1_570 ec11169_2319_1_865)) (ec11169_2319_1_868 (nat_lit 1) ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec11169_2319_1_1668)) (ec11169_2319_1_870 ec11169_2319_1_28 ec11169_2319_1_65 ec11169_2319_1_265 ec11169_2319_1_1466) ec11169_2319_1_450)))) ec11169_2319_1_814) (ec11169_2319_1_1892 sa)))

private theorem ec11169_2319_1_2694 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_925 (ec11169_2319_1_2534 sa C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_925 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2534 sa C B₀ i m) (ec11169_2319_1_2551 sa C B₀ i m)

private theorem ec11169_2319_1_2695 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_925 (ec11169_2319_1_2540 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_925 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2540 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2567 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2700 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_312 (ec11169_2319_1_2355 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2434 C i m ec11169_2319_1_312 (ec11169_2319_1_2096 C m) (ec11169_2319_1_2355 C m) (ec11169_2319_1_2691 C i m)

private theorem ec11169_2319_1_2701 :
    ∀ (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) (ec11169_2319_1_2096 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_515 ec11169_2319_1_312) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2430 C i m ec11169_2319_1_312 (ec11169_2319_1_2096 C m) (ec11169_2319_1_2355 C m) (ec11169_2319_1_2691 C i m)

private theorem ec11169_2319_1_2703 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_681 (ec11169_2319_1_2475 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_681 (ec11169_2319_1_545 C) (ec11169_2319_1_2475 sa C i m) (ec11169_2319_1_2690 sa C i m)

private theorem ec11169_2319_1_2705 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_188 (ec11169_2319_1_2315 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2434 C i m ec11169_2319_1_188 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2315 C m) (ec11169_2319_1_2700 C i m)

private theorem ec11169_2319_1_2706 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_902 (ec11169_2319_1_2525 sa C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_902 (ec11169_2319_1_2004 m) (ec11169_2319_1_2525 sa C B₀ i m) (ec11169_2319_1_2694 sa C B₀ i m)

private theorem ec11169_2319_1_2707 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_902 (ec11169_2319_1_2532 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_902 (ec11169_2319_1_2004 m) (ec11169_2319_1_2532 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2695 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2708 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_78 (ec11169_2319_1_2172 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2434 C i m ec11169_2319_1_78 (ec11169_2319_1_2093 C m) (ec11169_2319_1_2172 C m) (ec11169_2319_1_2705 C i m)

private theorem ec11169_2319_1_2710 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_628 (ec11169_2319_1_2449 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_628 (ec11169_2319_1_2089 sa i) (ec11169_2319_1_2449 sa C i m) (ec11169_2319_1_2703 sa C i m)

private theorem ec11169_2319_1_2713 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_49 ec11169_2319_1_437 :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2434 C i m ec11169_2319_1_49 (ec11169_2319_1_2124 C m) ec11169_2319_1_437 (ec11169_2319_1_2708 C i m)

private theorem ec11169_2319_1_2714 :
    ∀ (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_515 (nat_lit 1)) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2430 C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507109835375550098304500)) (ec11169_2319_1_2713 C i m)

private theorem ec11169_2319_1_2717 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_885 (ec11169_2319_1_2520 sa C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_885 (ec11169_2319_1_150 sa) (ec11169_2319_1_2520 sa C B₀ i m) (ec11169_2319_1_2706 sa C B₀ i m)

private theorem ec11169_2319_1_2718 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_609 (ec11169_2319_1_2404 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_609 (ec11169_2319_1_2108 C m) (ec11169_2319_1_2404 sa C i m) (ec11169_2319_1_2710 sa C i m)

private theorem ec11169_2319_1_2719 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_885 (ec11169_2319_1_2530 K ec_h0 ec_h1 Q sa C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_885 (ec11169_2319_1_150 sa) (ec11169_2319_1_2530 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2707 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2723 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2056 sa i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2685 sa i (ec11169_2319_1_2689 sa i (ec11169_2319_1_2255 sa i (ec11169_2319_1_2524 sa i (ec11169_2319_1_2384 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (ec11169_2319_1_2692 sa i (ec11169_2319_1_2406 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))

private theorem ec11169_2319_1_2724 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_593 (ec11169_2319_1_2391 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_593 (ec11169_2319_1_150 sa) (ec11169_2319_1_2391 sa C i m) (ec11169_2319_1_2718 sa C i m)

private theorem ec11169_2319_1_2725 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_839 (ec11169_2319_1_2492 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_839 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2492 C B₀ i m) (ec11169_2319_1_2717 sa C B₀ i m)

private theorem ec11169_2319_1_2727 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_839 (ec11169_2319_1_2499 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_839 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2499 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2719 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2728 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT ec11169_2319_1_248 (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2319_1_2005 i) ec11169_2319_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_2005 i) ec11169_2319_1_248) (ec11169_2319_1_2040 i) ec11169_2319_1_792 (ec11169_2319_1_101 (nat_lit 64) (ec11169_2319_1_2005 i) ec11169_2319_1_127 (ec11169_2319_1_2370 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i) (Nat.add ec11169_2319_1_1088 ec11169_2319_1_1046) ec11169_2319_1_792 (ec11169_2319_1_2040 i) (Nat.add ec11169_2319_1_480 ec11169_2319_1_554) (ec11169_2319_1_352 ec11169_2319_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2131 i) ec11169_2319_1_227 ec11169_2319_1_649 ec11169_2319_1_480 ec11169_2319_1_554 (ec11169_2319_1_2138 i ec11169_2319_1_5 ec11169_2319_1_227 ec11169_2319_1_374 (ec11169_2319_1_2375 i)) (ec11169_2319_1_2149 i ec11169_2319_1_615 ec11169_2319_1_512 (nat_lit 64) (ec11169_2319_1_2138 i ec11169_2319_1_69 ec11169_2319_1_615 ec11169_2319_1_654 (ec11169_2319_1_2342 i)))) (ec11169_2319_1_2137 i ec11169_2319_1_182 (ec11169_2319_1_2040 i) ec11169_2319_1_1075 (ec11169_2319_1_2135 i)) (nat_lit 9) ((by decide +kernel)) (ec11169_2319_1_2153 i ec11169_2319_1_1088 ec11169_2319_1_1046 Bool.true Bool.true (ec11169_2319_1_2153 i ec11169_2319_1_571 ec11169_2319_1_815 Bool.false Bool.true (ec11169_2319_1_2144 i ec11169_2319_1_511 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_2131 i) ec11169_2319_1_227 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_493 (nat_lit 0) (ec11169_2319_1_2137 i ec11169_2319_1_5 ec11169_2319_1_227 ec11169_2319_1_374 (ec11169_2319_1_2375 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_2131 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec11169_2319_1_227 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec11169_2319_1_2144 i ec11169_2319_1_778 Bool.true (nat_lit 63) (ec11169_2319_1_2143 i ec11169_2319_1_630 ec11169_2319_1_250 ec11169_2319_1_560 ec11169_2319_1_482 (ec11169_2319_1_2141 i ec11169_2319_1_615 ec11169_2319_1_536 (nat_lit 10) (ec11169_2319_1_2137 i ec11169_2319_1_69 ec11169_2319_1_615 ec11169_2319_1_654 (ec11169_2319_1_2342 i))) (ec11169_2319_1_2149 i ec11169_2319_1_127 ec11169_2319_1_418 (nat_lit 7) (ec11169_2319_1_2467 i)) ec11169_2319_1_1906))) (ec11169_2319_1_2153 i ec11169_2319_1_811 ec11169_2319_1_542 Bool.true Bool.true (ec11169_2319_1_2144 i ec11169_2319_1_766 Bool.true (nat_lit 9) (ec11169_2319_1_2143 i ec11169_2319_1_240 (ec11169_2319_1_2040 i) ec11169_2319_1_491 ec11169_2319_1_562 (ec11169_2319_1_2141 i ec11169_2319_1_127 ec11169_2319_1_373 (nat_lit 104857600000) (ec11169_2319_1_2137 i (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194304002640)) (ec11169_2319_1_2416 i))) (ec11169_2319_1_2138 i ec11169_2319_1_182 (ec11169_2319_1_2040 i) ec11169_2319_1_1075 (ec11169_2319_1_2135 i)) (ec11169_2319_1_2686 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_2144 i ec11169_2319_1_498 Bool.true (nat_lit 1048575999551) (ec11169_2319_1_2143 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2131 i)) (ec11169_2319_1_2467 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec11169_2319_1_2732 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_552 (ec11169_2319_1_2369 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_552 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2369 sa C i m) (ec11169_2319_1_2724 sa C i m)

private theorem ec11169_2319_1_2735 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_834 (ec11169_2319_1_2476 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_834 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2476 C B₀ i m) (ec11169_2319_1_2725 sa C B₀ i m)

private theorem ec11169_2319_1_2736 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_532 (ec11169_2319_1_2353 sa C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_532 (ec11169_2319_1_2005 i) (ec11169_2319_1_2353 sa C m) (ec11169_2319_1_2732 sa C i m)

private theorem ec11169_2319_1_2737 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) (ec11169_2319_1_2005 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 ec11169_2319_1_532) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2505 sa C i m ec11169_2319_1_532 (ec11169_2319_1_2005 i) (ec11169_2319_1_2353 sa C m) (ec11169_2319_1_2732 sa C i m)

private theorem ec11169_2319_1_2738 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_834 (ec11169_2319_1_2487 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_834 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2487 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2727 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2741 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_474 (ec11169_2319_1_2340 sa C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_474 (ec11169_2319_1_1940 sa C) (ec11169_2319_1_2340 sa C m) (ec11169_2319_1_2736 sa C i m)

private theorem ec11169_2319_1_2742 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) (ec11169_2319_1_1940 sa C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 ec11169_2319_1_474) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2505 sa C i m ec11169_2319_1_474 (ec11169_2319_1_1940 sa C) (ec11169_2319_1_2340 sa C m) (ec11169_2319_1_2736 sa C i m)

private theorem ec11169_2319_1_2745 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_798 (ec11169_2319_1_2456 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_798 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2456 C B₀ i m) (ec11169_2319_1_2735 sa C B₀ i m)

private theorem ec11169_2319_1_2747 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_798 (ec11169_2319_1_2468 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_798 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2468 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2738 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2748 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_372 (ec11169_2319_1_2206 sa C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_372 (ec11169_2319_1_2125 C m) (ec11169_2319_1_2206 sa C m) (ec11169_2319_1_2741 sa C i m)

private theorem ec11169_2319_1_2750 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_781 (ec11169_2319_1_2455 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_781 ec11169_2319_1_62 (ec11169_2319_1_2455 C B₀ i m) (ec11169_2319_1_2745 sa C B₀ i m)

private theorem ec11169_2319_1_2753 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_317 (ec11169_2319_1_2162 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_317 (ec11169_2319_1_79 sa) (ec11169_2319_1_2162 C m) (ec11169_2319_1_2748 sa C i m)

private theorem ec11169_2319_1_2755 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_781 (ec11169_2319_1_2466 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_781 ec11169_2319_1_62 (ec11169_2319_1_2466 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2747 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2757 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_197 (ec11169_2319_1_2110 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_197 ec11169_2319_1_615 (ec11169_2319_1_2110 C m) (ec11169_2319_1_2753 sa C i m)

private theorem ec11169_2319_1_2758 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) ec11169_2319_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 ec11169_2319_1_197) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2505 sa C i m ec11169_2319_1_197 ec11169_2319_1_615 (ec11169_2319_1_2110 C m) (ec11169_2319_1_2753 sa C i m)

private theorem ec11169_2319_1_2760 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_733 (ec11169_2319_1_2424 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_733 (ec11169_2319_1_2040 i) (ec11169_2319_1_2424 C B₀ i m) (ec11169_2319_1_2750 sa C B₀ i m)

private theorem ec11169_2319_1_2762 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_117 (ec11169_2319_1_813 C) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_117 (ec11169_2319_1_2023 m) (ec11169_2319_1_813 C) (ec11169_2319_1_2757 sa C i m)

private theorem ec11169_2319_1_2763 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_733 (ec11169_2319_1_2447 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_733 (ec11169_2319_1_2040 i) (ec11169_2319_1_2447 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2755 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2766 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_57 ec11169_2319_1_404 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2507 sa C i m ec11169_2319_1_57 (ec11169_2319_1_568 C) ec11169_2319_1_404 (ec11169_2319_1_2762 sa C i m)

private theorem ec11169_2319_1_2769 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_692 (ec11169_2319_1_2417 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_692 ec11169_2319_1_66 (ec11169_2319_1_2417 C B₀ i m) (ec11169_2319_1_2760 sa C B₀ i m)

private theorem ec11169_2319_1_2770 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2505 sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1661509641694961392745782830098022420)) (ec11169_2319_1_2766 sa C i m)

private theorem ec11169_2319_1_2772 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_692 (ec11169_2319_1_2446 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_692 ec11169_2319_1_66 (ec11169_2319_1_2446 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2763 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2774 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_127) (Nat.mul (nat_lit 1048576) ec11169_2319_1_769) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2519 sa C i m (nat_lit 1048576) (ec11169_2319_1_2770 sa C i m)

private theorem ec11169_2319_1_2777 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_659 (ec11169_2319_1_2415 C B₀ i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_659 ec11169_2319_1_64 (ec11169_2319_1_2415 C B₀ i m) (ec11169_2319_1_2769 sa C B₀ i m)

private theorem ec11169_2319_1_2780 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_659 (ec11169_2319_1_2444 K ec_h0 ec_h1 Q C i m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_659 ec11169_2319_1_64 (ec11169_2319_1_2444 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2772 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2782 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_633 (ec11169_2319_1_2397 C B₀ m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_633 (ec11169_2319_1_2005 i) (ec11169_2319_1_2397 C B₀ m) (ec11169_2319_1_2777 sa C B₀ i m)

private theorem ec11169_2319_1_2786 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_633 (ec11169_2319_1_2409 K ec_h0 ec_h1 Q C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_633 (ec11169_2319_1_2005 i) (ec11169_2319_1_2409 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2780 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2789 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_605 (ec11169_2319_1_2392 C B₀ m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_605 ec11169_2319_1_65 (ec11169_2319_1_2392 C B₀ m) (ec11169_2319_1_2782 sa C B₀ i m)

private theorem ec11169_2319_1_2792 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_605 (ec11169_2319_1_2405 K ec_h0 ec_h1 Q C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_605 ec11169_2319_1_65 (ec11169_2319_1_2405 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2786 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2794 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_581 (ec11169_2319_1_2385 C B₀ m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_581 (ec11169_2319_1_686 B₀) (ec11169_2319_1_2385 C B₀ m) (ec11169_2319_1_2789 sa C B₀ i m)

private theorem ec11169_2319_1_2795 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m)) (ec11169_2319_1_686 B₀) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 ec11169_2319_1_581) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_581 (ec11169_2319_1_686 B₀) (ec11169_2319_1_2385 C B₀ m) (ec11169_2319_1_2789 sa C B₀ i m)

private theorem ec11169_2319_1_2799 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 ec11169_2319_1_581) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_581 (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) (ec11169_2319_1_2394 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2792 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2800 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_581 (ec11169_2319_1_2394 K ec_h0 ec_h1 Q C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_581 (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) (ec11169_2319_1_2394 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2792 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2802 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_551 (ec11169_2319_1_2380 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_551 (ec11169_2319_1_63 B₀) (ec11169_2319_1_2380 C m) (ec11169_2319_1_2794 sa C B₀ i m)

private theorem ec11169_2319_1_2806 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_551 (ec11169_2319_1_2380 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_551 (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) (ec11169_2319_1_2380 C m) (ec11169_2319_1_2800 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2808 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_518 (ec11169_2319_1_2362 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m) (ec11169_2319_1_2802 sa C B₀ i m)

private theorem ec11169_2319_1_2812 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_518 (ec11169_2319_1_2362 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m) (ec11169_2319_1_2806 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2813 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_495 (ec11169_2319_1_2331 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m) (ec11169_2319_1_2808 sa C B₀ i m)

private theorem ec11169_2319_1_2819 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_444 (ec11169_2319_1_2306 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m) (ec11169_2319_1_2813 sa C B₀ i m)

private theorem ec11169_2319_1_2820 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_495 (ec11169_2319_1_2331 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m) (ec11169_2319_1_2812 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2825 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_303 (ec11169_2319_1_2256 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m) (ec11169_2319_1_2819 sa C B₀ i m)

private theorem ec11169_2319_1_2826 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_444 (ec11169_2319_1_2306 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m) (ec11169_2319_1_2820 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2833 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_165 (ec11169_2319_1_2226 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m) (ec11169_2319_1_2825 sa C B₀ i m)

private theorem ec11169_2319_1_2834 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 ec11169_2319_1_165) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m) (ec11169_2319_1_2825 sa C B₀ i m)

private theorem ec11169_2319_1_2835 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_303 (ec11169_2319_1_2256 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m) (ec11169_2319_1_2826 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2840 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_83 (ec11169_2319_1_2116 C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m) (ec11169_2319_1_2833 sa C B₀ i m)

private theorem ec11169_2319_1_2841 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 ec11169_2319_1_165) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m) (ec11169_2319_1_2835 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2842 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_165 (ec11169_2319_1_2226 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m) (ec11169_2319_1_2835 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2846 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_33 ec11169_2319_1_421 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2547 sa C B₀ i m ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421 (ec11169_2319_1_2840 sa C B₀ i m)

private theorem ec11169_2319_1_2849 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_83 (ec11169_2319_1_2116 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m) (ec11169_2319_1_2842 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2853 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2550 sa C B₀ i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060123496448)) (ec11169_2319_1_2846 sa C B₀ i m)

private theorem ec11169_2319_1_2854 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2545 sa C B₀ i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2546 sa C B₀ i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060123496448)) (ec11169_2319_1_2846 sa C B₀ i m)

private theorem ec11169_2319_1_2857 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_33 ec11169_2319_1_421 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2570 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421 (ec11169_2319_1_2849 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2861 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2549 sa C B₀ i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_127) (Nat.mul (nat_lit 1048576) ec11169_2319_1_972) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2554 sa C B₀ i m ec11169_2319_1_127 ec11169_2319_1_972 (nat_lit 1048576) (ec11169_2319_1_2853 sa C B₀ i m)

private theorem ec11169_2319_1_2863 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2319_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_946 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060123496448)) (ec11169_2319_1_2857 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2864 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_946 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060123496448)) (ec11169_2319_1_2857 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2870 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_127) (Nat.mul (nat_lit 1048576) ec11169_2319_1_972) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2578 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_127 ec11169_2319_1_972 (nat_lit 1048576) (ec11169_2319_1_2864 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2898 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.mul (Nat.succ (nat_lit 57042534399)) ec11169_2319_1_1475) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1475 Bool.true (nat_lit 57042534399) (ec11169_2319_1_2553 sa C B₀ i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_1028 ec11169_2319_1_1134 (ec11169_2319_1_2564 sa C B₀ i m (nat_lit 69) (ec11169_2319_1_2854 sa C B₀ i m)) (ec11169_2319_1_2554 sa C B₀ i m ec11169_2319_1_615 ec11169_2319_1_1097 (nat_lit 100) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m) (ec11169_2319_1_2825 sa C B₀ i m))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)

private theorem ec11169_2319_1_2899 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m))) (Nat.add ec11169_2319_1_1009 ec11169_2319_1_1064) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2577 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1009 ec11169_2319_1_1064 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421 (ec11169_2319_1_2849 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m) (ec11169_2319_1_2842 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2906 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 23611832414348225019903)) ec11169_2319_1_1470) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1470 Bool.false (nat_lit 23611832414348225019903) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_1014 ec11169_2319_1_1130 (ec11169_2319_1_2586 K ec_h0 ec_h1 Q sa C i m (nat_lit 100000) (ec11169_2319_1_2863 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m) (ec11169_2319_1_2826 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_656)

private theorem ec11169_2319_1_2909 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1825 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1483 ec11169_2319_1_1825) (Bool.or Bool.true Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1483 ec11169_2319_1_1825 Bool.true Bool.false (ec11169_2319_1_2898 sa C B₀ i m)

private theorem ec11169_2319_1_2911 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1353 → @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1458 ec11169_2319_1_1353) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2171 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1458 ec11169_2319_1_1353 (ec11169_2319_1_2899 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2915 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1482 ec11169_2319_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1482 ec11169_2319_1_1714 Bool.false Bool.false (ec11169_2319_1_2906 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2917 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT ec11169_2319_1_222 ec11169_2319_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1028 ec11169_2319_1_1134) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2582 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_222 ec11169_2319_1_632 ec11169_2319_1_1028 ec11169_2319_1_1134 (ec11169_2319_1_2586 K ec_h0 ec_h1 Q sa C i m (nat_lit 69) (ec11169_2319_1_2863 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2578 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_1097 (nat_lit 100) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m) (ec11169_2319_1_2835 K ec_h0 ec_h1 Q sa C i m)))

private theorem ec11169_2319_1_2918 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1028 ec11169_2319_1_1134) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2917 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec11169_2319_1_2925 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 57042534399)) ec11169_2319_1_1475) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1475 Bool.true (nat_lit 57042534399) (ec11169_2319_1_2918 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2929 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1825 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1483 ec11169_2319_1_1825) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1483 ec11169_2319_1_1825 Bool.true Bool.false (ec11169_2319_1_2925 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2934 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1320 ec11169_2319_1_1507) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2553 sa C B₀ i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1320 ec11169_2319_1_1507 (ec11169_2319_1_2559 sa C B₀ i m (ec11169_2319_1_2040 i) ec11169_2319_1_1305 (nat_lit 65536) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_733 (ec11169_2319_1_2040 i) (ec11169_2319_1_2424 C B₀ i m) (ec11169_2319_1_2750 sa C B₀ i m))) (ec11169_2319_1_2555 sa C B₀ i m (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1260 ec11169_2319_1_1020 (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_633 (ec11169_2319_1_2005 i) (ec11169_2319_1_2397 C B₀ m) (ec11169_2319_1_2777 sa C B₀ i m)) (ec11169_2319_1_2861 sa C B₀ i m))

private theorem ec11169_2319_1_2938 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1320 ec11169_2319_1_1507) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2934 sa C B₀ i m (ec11169_2319_1_2046 i (ec11169_2319_1_2371 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_2942 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1543 ec11169_2319_1_1636) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1543 ec11169_2319_1_1636 Bool.true Bool.false (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1528 Bool.true (nat_lit 343597383679) (ec11169_2319_1_2516 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2319_1_568 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_545 C) ec11169_2319_1_255) ec11169_2319_1_821 ec11169_2319_1_1432 (ec11169_2319_1_2514 sa C i m (ec11169_2319_1_568 C) ec11169_2319_1_797 (nat_lit 65536) (ec11169_2319_1_2506 sa C i m ec11169_2319_1_57 (ec11169_2319_1_568 C) ec11169_2319_1_404 (ec11169_2319_1_2762 sa C i m))) (ec11169_2319_1_2511 sa C i m (ec11169_2319_1_545 C) ec11169_2319_1_255 ec11169_2319_1_1127 ec11169_2319_1_809 (ec11169_2319_1_2505 sa C i m ec11169_2319_1_681 (ec11169_2319_1_545 C) (ec11169_2319_1_2475 sa C i m) (ec11169_2319_1_2690 sa C i m)) (ec11169_2319_1_2774 sa C i m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_545 C)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec11169_2319_1_501 C)).1))) (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1622 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2513 sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2061 sa i) ec11169_2319_1_973 ec11169_2319_1_1449 (ec11169_2319_1_2506 sa C i m ec11169_2319_1_552 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2369 sa C i m) (ec11169_2319_1_2724 sa C i m)) (ec11169_2319_1_2511 sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1019 ec11169_2319_1_950 (ec11169_2319_1_2505 sa C i m ec11169_2319_1_593 (ec11169_2319_1_150 sa) (ec11169_2319_1_2391 sa C i m) (ec11169_2319_1_2718 sa C i m)) (ec11169_2319_1_2737 sa C i m)) (ec11169_2319_1_2406 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_2945 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec11169_2319_1_1744) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1744 Bool.true (nat_lit 343597383679) (ec11169_2319_1_2938 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2946 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_1783 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1799 ec11169_2319_1_1783) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1799 ec11169_2319_1_1783 Bool.true Bool.true (ec11169_2319_1_2942 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2954 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1320 ec11169_2319_1_1507) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2582 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_1320 ec11169_2319_1_1507 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2040 i) ec11169_2319_1_1305 (nat_lit 65536) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_733 (ec11169_2319_1_2040 i) (ec11169_2319_1_2447 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2755 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2576 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_1260 ec11169_2319_1_1020 (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_633 (ec11169_2319_1_2005 i) (ec11169_2319_1_2409 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2780 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2870 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2963 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1320 ec11169_2319_1_1507) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2954 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2046 i (ec11169_2319_1_2422 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))

private theorem ec11169_2319_1_2964 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1458 ec11169_2319_1_1353) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2556 sa C B₀ i m (ec11169_2319_1_2171 C m) (ec11169_2319_1_2014 C m) ec11169_2319_1_1458 ec11169_2319_1_1353 (ec11169_2319_1_2558 sa C B₀ i m (ec11169_2319_1_2045 C m) (ec11169_2319_1_2026 m) ec11169_2319_1_1009 ec11169_2319_1_1064 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421 (ec11169_2319_1_2840 sa C B₀ i m)) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m) (ec11169_2319_1_2833 sa C B₀ i m))) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_834 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2476 C B₀ i m) (ec11169_2319_1_2725 sa C B₀ i m))

private theorem ec11169_2319_1_2970 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec11169_2319_1_1744) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1744 Bool.true (nat_lit 343597383679) (ec11169_2319_1_2963 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2973 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1458 ec11169_2319_1_1353) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2964 sa C B₀ i m (ec11169_2319_1_2688 C m)

private theorem ec11169_2319_1_2979 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.mul (Nat.succ (nat_lit 68719476735)) ec11169_2319_1_1728) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1728 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2973 sa C B₀ i m)

private theorem ec11169_2319_1_2982 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Real (ec11169_2319_1_2014 C m) (ec11169_2319_1_2171 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1458 ec11169_2319_1_1353) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2911 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_834 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2487 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2727 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_2983 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1735 ec11169_2319_1_1623) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1735 ec11169_2319_1_1623 Bool.false Bool.false (ec11169_2319_1_2979 sa C B₀ i m)

private theorem ec11169_2319_1_2984 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1441 ec11169_2319_1_1494) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1441 ec11169_2319_1_1494 Bool.true Bool.true (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1427 Bool.true (nat_lit 327684) (ec11169_2319_1_2516 sa C i m (ec11169_2319_1_1940 sa C) (ec11169_2319_1_2005 i) ec11169_2319_1_923 ec11169_2319_1_950 (ec11169_2319_1_2506 sa C i m ec11169_2319_1_474 (ec11169_2319_1_1940 sa C) (ec11169_2319_1_2340 sa C m) (ec11169_2319_1_2736 sa C i m)) (ec11169_2319_1_2737 sa C i m) (ec11169_2319_1_2345 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_2517 sa C i m ec11169_2319_1_836 ec11169_2319_1_1319 Bool.true Bool.true (ec11169_2319_1_2510 sa C i m ec11169_2319_1_794 Bool.true (nat_lit 415377410423740346925431283504906239) (ec11169_2319_1_2516 sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_769 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2504 sa C i m)) (ec11169_2319_1_2770 sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1287 Bool.true (nat_lit 2251799813685247) (ec11169_2319_1_2516 sa C i m ec11169_2319_1_632 ec11169_2319_1_241 ec11169_2319_1_892 ec11169_2319_1_796 (ec11169_2319_1_2514 sa C i m ec11169_2319_1_615 ec11169_2319_1_848 (nat_lit 100) (ec11169_2319_1_2506 sa C i m ec11169_2319_1_197 ec11169_2319_1_615 (ec11169_2319_1_2110 C m) (ec11169_2319_1_2753 sa C i m))) (ec11169_2319_1_2519 sa C i m (nat_lit 70) (ec11169_2319_1_2770 sa C i m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))

private theorem ec11169_2319_1_2987 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1482 ec11169_2319_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1482 ec11169_2319_1_1714 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1470 Bool.false (nat_lit 23611832414348225019903) (ec11169_2319_1_2556 sa C B₀ i m ec11169_2319_1_247 ec11169_2319_1_214 ec11169_2319_1_1014 ec11169_2319_1_1130 (ec11169_2319_1_2564 sa C B₀ i m (nat_lit 100000) (ec11169_2319_1_2854 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m) (ec11169_2319_1_2819 sa C B₀ i m)) ec11169_2319_1_656)) (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1708 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2556 sa C B₀ i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1372 ec11169_2319_1_1424 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_839 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2492 C B₀ i m) (ec11169_2319_1_2717 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_925 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2534 sa C B₀ i m) (ec11169_2319_1_2551 sa C B₀ i m)) (ec11169_2319_1_2461 sa i)))

private theorem ec11169_2319_1_2988 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_1843 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1753 ec11169_2319_1_1843) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1753 ec11169_2319_1_1843 Bool.true Bool.true (ec11169_2319_1_2984 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_2989 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1458 ec11169_2319_1_1353) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2982 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2688 C m)

private theorem ec11169_2319_1_2994 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 68719476735)) ec11169_2319_1_1728) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1728 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2989 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_2997 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1735 ec11169_2319_1_1623) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1735 ec11169_2319_1_1623 Bool.false Bool.false (ec11169_2319_1_2994 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3002 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1482 ec11169_2319_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2915 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1708 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2062 sa i) ec11169_2319_1_1372 ec11169_2319_1_1424 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_839 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2499 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2719 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_925 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2540 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2567 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2461 sa i)))

private theorem ec11169_2319_1_3004 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2074 C m) (ec11169_2319_1_63 B₀) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1486 ec11169_2319_1_1208) Bool.false :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2557 sa C B₀ i m (ec11169_2319_1_2074 C m) (ec11169_2319_1_63 B₀) ec11169_2319_1_1486 ec11169_2319_1_1208 (ec11169_2319_1_2558 sa C B₀ i m (ec11169_2319_1_2033 C m) ec11169_2319_1_127 ec11169_2319_1_1191 ec11169_2319_1_977 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m) (ec11169_2319_1_2802 sa C B₀ i m)) (ec11169_2319_1_2854 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_551 (ec11169_2319_1_63 B₀) (ec11169_2319_1_2380 C m) (ec11169_2319_1_2794 sa C B₀ i m))

private theorem ec11169_2319_1_3012 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1566 ec11169_2319_1_1081) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1566 ec11169_2319_1_1081 Bool.false Bool.true (ec11169_2319_1_2557 sa C B₀ i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_63 B₀)) (ec11169_2319_1_686 B₀) ec11169_2319_1_1217 ec11169_2319_1_1230 (ec11169_2319_1_2559 sa C B₀ i m (ec11169_2319_1_63 B₀) ec11169_2319_1_1204 (nat_lit 1048576) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_551 (ec11169_2319_1_63 B₀) (ec11169_2319_1_2380 C m) (ec11169_2319_1_2794 sa C B₀ i m))) (ec11169_2319_1_2795 sa C B₀ i m) (ec11169_2319_1_715 B₀ (ec11169_2319_1_63 B₀) (ec11169_2319_1_708 B₀ ec11169_2319_1_355 (ec11169_2319_1_123 B₀) (ec11169_2319_1_1339 B₀))).1) (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1008 Bool.true (nat_lit 2361183241074537368225054719) (ec11169_2319_1_2553 sa C B₀ i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_972 (ec11169_2319_1_2560 sa C B₀ i m) (ec11169_2319_1_2853 sa C B₀ i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec11169_2319_1_3014 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1856 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1731 ec11169_2319_1_1856) (Bool.or Bool.true Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1731 ec11169_2319_1_1856 Bool.true Bool.true (ec11169_2319_1_3012 sa C B₀ i m)

private theorem ec11169_2319_1_3015 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1555 ec11169_2319_1_1369) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1555 ec11169_2319_1_1369 Bool.false Bool.true (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1535 Bool.false (nat_lit 22517998136852479) (ec11169_2319_1_2513 sa C i m (ec11169_2319_1_2048 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_568 C) (ec11169_2319_1_2023 m)) ec11169_2319_1_1158 ec11169_2319_1_1250 (ec11169_2319_1_2506 sa C i m ec11169_2319_1_690 (ec11169_2319_1_2048 C m) (ec11169_2319_1_2482 sa C i m) (ec11169_2319_1_2508 sa C i m)) (ec11169_2319_1_2511 sa C i m (ec11169_2319_1_568 C) (ec11169_2319_1_2023 m) ec11169_2319_1_799 ec11169_2319_1_832 (ec11169_2319_1_2505 sa C i m ec11169_2319_1_57 (ec11169_2319_1_568 C) ec11169_2319_1_404 (ec11169_2319_1_2762 sa C i m)) (ec11169_2319_1_2505 sa C i m ec11169_2319_1_117 (ec11169_2319_1_2023 m) (ec11169_2319_1_813 C) (ec11169_2319_1_2757 sa C i m))) ((ec11169_2319_1_2057 C m).2.2.2.2.2.2.2.2.2.2.1 ((ec11169_2319_1_2057 C m).1 (ec11169_2319_1_325 (ec11169_2319_1_954 C) (Nat.add ec11169_2319_1_405 ec11169_2319_1_1024) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_545 C) (nat_lit 0) ec11169_2319_1_477 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_1111 C)) (ec11169_2319_1_1117 C ec11169_2319_1_100 (ec11169_2319_1_545 C) (ec11169_2319_1_623 C) (ec11169_2319_1_1116 C)) (nat_lit 0) ((by decide +kernel)) (ec11169_2319_1_1142 C ec11169_2319_1_405 ec11169_2319_1_1024 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_1111 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_67 C) (nat_lit 0) ec11169_2319_1_296 (ec11169_2319_1_1135 C) (ec11169_2319_1_1115 C (nat_lit 1) (ec11169_2319_1_67 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_1772 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1) (ec11169_2319_1_1142 C ec11169_2319_1_470 ec11169_2319_1_819 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_1111 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_216 (nat_lit 0) ec11169_2319_1_416 (ec11169_2319_1_1135 C) (ec11169_2319_1_1115 C ec11169_2319_1_16 ec11169_2319_1_216 (ec11169_2319_1_340 C) (ec11169_2319_1_1651 C)) (ec11169_2319_1_198 ec11169_2319_1_651 ec11169_2319_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_216 (nat_lit 0) ec11169_2319_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2319_1_765) (ec11169_2319_1_783 ec11169_2319_1_47 ec11169_2319_1_216 ec11169_2319_1_398 ec11169_2319_1_774) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2319_1_765 ec11169_2319_1_454 ec11169_2319_1_580 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2319_1_765 ec11169_2319_1_260 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2319_1_765 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2319_1_765) (ec11169_2319_1_762 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1384) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec11169_2319_1_765 ec11169_2319_1_237 ec11169_2319_1_216 ec11169_2319_1_290 ec11169_2319_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2319_1_765 ec11169_2319_1_127 ec11169_2319_1_196 (nat_lit 5) (ec11169_2319_1_783 (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec11169_2319_1_1384)) (ec11169_2319_1_762 ec11169_2319_1_47 ec11169_2319_1_216 ec11169_2319_1_398 ec11169_2319_1_774) ec11169_2319_1_653)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2319_1_1111 C) (ec11169_2319_1_469 C) (ec11169_2319_1_545 C) ec11169_2319_1_613 ec11169_2319_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2319_1_1111 C) (ec11169_2319_1_67 C) ec11169_2319_1_216 ec11169_2319_1_326 ec11169_2319_1_408 (ec11169_2319_1_1117 C (nat_lit 1) (ec11169_2319_1_67 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2319_1_1772 C)) (ec11169_2319_1_1117 C ec11169_2319_1_16 ec11169_2319_1_216 (ec11169_2319_1_340 C) (ec11169_2319_1_1651 C))) (ec11169_2319_1_1115 C ec11169_2319_1_100 (ec11169_2319_1_545 C) (ec11169_2319_1_623 C) (ec11169_2319_1_1116 C)) (ec11169_2319_1_171 C))))) (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_2723 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a)))))) (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1350 Bool.true (nat_lit 22517654539141114) (ec11169_2319_1_2516 sa C i m ec11169_2319_1_248 (ec11169_2319_1_2005 i) ec11169_2319_1_795 ec11169_2319_1_950 (ec11169_2319_1_2514 sa C i m ec11169_2319_1_127 ec11169_2319_1_767 (nat_lit 18446744073709551616) (ec11169_2319_1_2506 sa C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1661509641694961392745782830098022420)) (ec11169_2319_1_2766 sa C i m))) (ec11169_2319_1_2737 sa C i m) (ec11169_2319_1_2728 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_3020 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_1801 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1758 ec11169_2319_1_1801) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1758 ec11169_2319_1_1801 Bool.true Bool.true (ec11169_2319_1_3015 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3022 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2074 C m) (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1486 ec11169_2319_1_1208) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2074 C m) (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) ec11169_2319_1_1486 ec11169_2319_1_1208 (ec11169_2319_1_2577 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2033 C m) ec11169_2319_1_127 ec11169_2319_1_1191 ec11169_2319_1_977 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m) (ec11169_2319_1_2806 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2863 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_551 (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) (ec11169_2319_1_2380 C m) (ec11169_2319_1_2800 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_3025 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1109 ec11169_2319_1_1611) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1109 ec11169_2319_1_1611 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1059 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2557 sa C B₀ i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2045 C m) (nat_lit 0) ec11169_2319_1_1017 (ec11169_2319_1_2560 sa C B₀ i m) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421 (ec11169_2319_1_2840 sa C B₀ i m)) (ec11169_2319_1_2109 C m (ec11169_2319_1_2034 m (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_2685 sa i (ec11169_2319_1_2693 sa i (ec11169_2319_1_2255 sa i (ec11169_2319_1_2524 sa i (ec11169_2319_1_2371 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (ec11169_2319_1_2692 sa i (ec11169_2319_1_2386 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1))) (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1595 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2557 sa C B₀ i m (ec11169_2319_1_2030 C m) (ec11169_2319_1_2071 C m) ec11169_2319_1_1341 ec11169_2319_1_1179 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_798 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2456 C B₀ i m) (ec11169_2319_1_2735 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m) (ec11169_2319_1_2808 sa C B₀ i m)) (ec11169_2319_1_2222 C m (ec11169_2319_1_2039 C m (ec11169_2319_1_2118 sa i m (ec11169_2319_1_2140 sa i (ec11169_2319_1_2145 sa i (ec11169_2319_1_2365 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (ec11169_2319_1_2210 sa i)) (ec11169_2319_1_2285 sa i)) (ec11169_2319_1_2254 sa i m a))))))

private theorem ec11169_2319_1_3028 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1198 ec11169_2319_1_1490) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2553 sa C B₀ i m (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) ec11169_2319_1_1198 ec11169_2319_1_1490 (ec11169_2319_1_2559 sa C B₀ i m (ec11169_2319_1_2071 C m) ec11169_2319_1_1180 (nat_lit 65536) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m) (ec11169_2319_1_2808 sa C B₀ i m))) (ec11169_2319_1_2555 sa C B₀ i m (ec11169_2319_1_2033 C m) ec11169_2319_1_255 ec11169_2319_1_1193 ec11169_2319_1_1020 (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m) (ec11169_2319_1_2802 sa C B₀ i m)) (ec11169_2319_1_2861 sa C B₀ i m))

private theorem ec11169_2319_1_3029 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1198 ec11169_2319_1_1490) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_3028 sa C B₀ i m (ec11169_2319_1_2181 C m)

private theorem ec11169_2319_1_3030 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1566 ec11169_2319_1_1081) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1566 ec11169_2319_1_1081 Bool.false Bool.true (ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_1986 K ec_h0 ec_h1 Q)) (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) ec11169_2319_1_1217 ec11169_2319_1_1230 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) ec11169_2319_1_1204 (nat_lit 1048576) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_551 (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) (ec11169_2319_1_2380 C m) (ec11169_2319_1_2800 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2799 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_1990 K ec_h0 ec_h1 Q (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) (ec11169_2319_1_760 K ec_h0 ec_h1 Q ec11169_2319_1_355 (ec11169_2319_1_1996 K ec_h0 ec_h1 Q) (ec11169_2319_1_1987 K ec_h0 ec_h1 Q))).1) (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1008 Bool.true (nat_lit 2361183241074537368225054719) (ec11169_2319_1_2582 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_972 (ec11169_2319_1_2573 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2864 K ec_h0 ec_h1 Q sa C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec11169_2319_1_3033 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1658 ec11169_2319_1_1533) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1658 ec11169_2319_1_1533 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1652 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2556 sa C B₀ i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1302 ec11169_2319_1_1329 (ec11169_2319_1_2559 sa C B₀ i m ec11169_2319_1_64 ec11169_2319_1_1281 (nat_lit 5) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_659 ec11169_2319_1_64 (ec11169_2319_1_2415 C B₀ i m) (ec11169_2319_1_2769 sa C B₀ i m))) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_781 ec11169_2319_1_62 (ec11169_2319_1_2455 C B₀ i m) (ec11169_2319_1_2745 sa C B₀ i m)) ec11169_2319_1_234)) (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1517 Bool.false (nat_lit 22517998136852478) (ec11169_2319_1_2557 sa C B₀ i m ec11169_2319_1_353 (ec11169_2319_1_686 B₀) ec11169_2319_1_1161 ec11169_2319_1_1230 (ec11169_2319_1_2559 sa C B₀ i m ec11169_2319_1_214 ec11169_2319_1_1125 (nat_lit 1048576) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m) (ec11169_2319_1_2819 sa C B₀ i m))) (ec11169_2319_1_2795 sa C B₀ i m) (ec11169_2319_1_715 B₀ ec11169_2319_1_214 (ec11169_2319_1_691 B₀ ec11169_2319_1_355 (ec11169_2319_1_123 B₀) (ec11169_2319_1_1339 B₀))).1))

private theorem ec11169_2319_1_3034 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.mul (Nat.succ (nat_lit 1048575)) ec11169_2319_1_1705) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1705 Bool.true (nat_lit 1048575) (ec11169_2319_1_3029 sa C B₀ i m)

private theorem ec11169_2319_1_3037 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1856 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1731 ec11169_2319_1_1856) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1731 ec11169_2319_1_1856 Bool.true Bool.true (ec11169_2319_1_3030 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3039 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1752 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1715 ec11169_2319_1_1752) (Bool.or Bool.true Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1715 ec11169_2319_1_1752 Bool.true Bool.true (ec11169_2319_1_3034 sa C B₀ i m)

private theorem ec11169_2319_1_3041 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1109 ec11169_2319_1_1611) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1109 ec11169_2319_1_1611 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1059 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2045 C m) (nat_lit 0) ec11169_2319_1_1017 (ec11169_2319_1_2573 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421 (ec11169_2319_1_2849 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2109 C m (ec11169_2319_1_2034 m (ec11169_2319_1_2166 sa i m (ec11169_2319_1_2189 sa i (ec11169_2319_1_2685 sa i (ec11169_2319_1_2693 sa i (ec11169_2319_1_2255 sa i (ec11169_2319_1_2524 sa i (ec11169_2319_1_2422 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)) (ec11169_2319_1_2692 sa i (ec11169_2319_1_2448 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2491 sa i)) (ec11169_2319_1_2354 sa i m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1))) (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1595 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2030 C m) (ec11169_2319_1_2071 C m) ec11169_2319_1_1341 ec11169_2319_1_1179 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_798 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2468 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2738 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m) (ec11169_2319_1_2812 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2222 C m (ec11169_2319_1_2039 C m (ec11169_2319_1_2118 sa i m (ec11169_2319_1_2140 sa i (ec11169_2319_1_2145 sa i (ec11169_2319_1_2408 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (ec11169_2319_1_2210 sa i)) (ec11169_2319_1_2285 sa i)) (ec11169_2319_1_2254 sa i m a))))))

private theorem ec11169_2319_1_3047 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @LT.lt Real Real.instLT (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1198 ec11169_2319_1_1490) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2582 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) ec11169_2319_1_1198 ec11169_2319_1_1490 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2071 C m) ec11169_2319_1_1180 (nat_lit 65536) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m) (ec11169_2319_1_2812 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2576 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2033 C m) ec11169_2319_1_255 ec11169_2319_1_1193 ec11169_2319_1_1020 (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m) (ec11169_2319_1_2806 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2870 K ec_h0 ec_h1 Q sa C i m))

private theorem ec11169_2319_1_3048 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1198 ec11169_2319_1_1490) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3047 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2181 C m)

private theorem ec11169_2319_1_3050 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1658 ec11169_2319_1_1533) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1658 ec11169_2319_1_1533 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1652 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_142 ec11169_2319_1_62 ec11169_2319_1_1302 ec11169_2319_1_1329 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_64 ec11169_2319_1_1281 (nat_lit 5) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_659 ec11169_2319_1_64 (ec11169_2319_1_2444 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2772 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_781 ec11169_2319_1_62 (ec11169_2319_1_2466 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2747 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_234)) (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1517 Bool.false (nat_lit 22517998136852478) (ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_353 (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) ec11169_2319_1_1161 ec11169_2319_1_1230 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_214 ec11169_2319_1_1125 (nat_lit 1048576) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m) (ec11169_2319_1_2826 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2799 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_1990 K ec_h0 ec_h1 Q ec11169_2319_1_214 (ec11169_2319_1_757 K ec_h0 ec_h1 Q ec11169_2319_1_355 (ec11169_2319_1_1996 K ec_h0 ec_h1 Q) (ec11169_2319_1_1987 K ec_h0 ec_h1 Q))).1))

private theorem ec11169_2319_1_3052 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ (nat_lit 1048575)) ec11169_2319_1_1705) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1705 Bool.true (nat_lit 1048575) (ec11169_2319_1_3048 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3055 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1752 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1715 ec11169_2319_1_1752) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1715 ec11169_2319_1_1752 Bool.true Bool.true (ec11169_2319_1_3052 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3075 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1771 ec11169_2319_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1771 ec11169_2319_1_1568 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1767 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2556 sa C B₀ i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1657 ec11169_2319_1_1239 (ec11169_2319_1_2558 sa C B₀ i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1307 ec11169_2319_1_1324 (ec11169_2319_1_2559 sa C B₀ i m ec11169_2319_1_66 ec11169_2319_1_1292 (nat_lit 5) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_692 ec11169_2319_1_66 (ec11169_2319_1_2417 C B₀ i m) (ec11169_2319_1_2760 sa C B₀ i m))) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_781 ec11169_2319_1_62 (ec11169_2319_1_2455 C B₀ i m) (ec11169_2319_1_2745 sa C B₀ i m))) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_605 ec11169_2319_1_65 (ec11169_2319_1_2392 C B₀ m) (ec11169_2319_1_2782 sa C B₀ i m)) ec11169_2319_1_450)) (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1553 Bool.false (nat_lit 6710886399) (ec11169_2319_1_2557 sa C B₀ i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1119 ec11169_2319_1_1301 (ec11169_2319_1_2559 sa C B₀ i m ec11169_2319_1_615 ec11169_2319_1_1089 (nat_lit 594) (ec11169_2319_1_2834 sa C B₀ i m)) (ec11169_2319_1_2554 sa C B₀ i m ec11169_2319_1_64 ec11169_2319_1_1280 (nat_lit 256) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_659 ec11169_2319_1_64 (ec11169_2319_1_2415 C B₀ i m) (ec11169_2319_1_2769 sa C B₀ i m))) ec11169_2319_1_457))

private theorem ec11169_2319_1_3080 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1771 ec11169_2319_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1771 ec11169_2319_1_1568 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1767 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_384 ec11169_2319_1_65 ec11169_2319_1_1657 ec11169_2319_1_1239 (ec11169_2319_1_2577 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_119 ec11169_2319_1_62 ec11169_2319_1_1307 ec11169_2319_1_1324 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_66 ec11169_2319_1_1292 (nat_lit 5) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_692 ec11169_2319_1_66 (ec11169_2319_1_2446 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2763 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_781 ec11169_2319_1_62 (ec11169_2319_1_2466 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2747 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_605 ec11169_2319_1_65 (ec11169_2319_1_2405 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2786 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_450)) (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1553 Bool.false (nat_lit 6710886399) (ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_635 ec11169_2319_1_137 ec11169_2319_1_1119 ec11169_2319_1_1301 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_1089 (nat_lit 594) (ec11169_2319_1_2841 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2578 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_64 ec11169_2319_1_1280 (nat_lit 256) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_659 ec11169_2319_1_64 (ec11169_2319_1_2444 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2772 K ec_h0 ec_h1 Q sa C i m))) ec11169_2319_1_457))

private theorem ec11169_2319_1_3082 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1724 ec11169_2319_1_1774) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1724 ec11169_2319_1_1774 Bool.false Bool.true (ec11169_2319_1_2517 sa C i m ec11169_2319_1_1440 ec11169_2319_1_1420 Bool.false Bool.false (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1425 Bool.false (nat_lit 22517998136852479) (ec11169_2319_1_2513 sa C i m (ec11169_2319_1_2023 m) (ec11169_2319_1_2089 sa i) ec11169_2319_1_822 ec11169_2319_1_1106 (ec11169_2319_1_2506 sa C i m ec11169_2319_1_117 (ec11169_2319_1_2023 m) (ec11169_2319_1_813 C) (ec11169_2319_1_2757 sa C i m)) (ec11169_2319_1_2505 sa C i m ec11169_2319_1_628 (ec11169_2319_1_2089 sa i) (ec11169_2319_1_2449 sa C i m) (ec11169_2319_1_2703 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_2004 m) (ec11169_2319_1_2056 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec11169_2319_1_2004 m) (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2056 sa i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2004 m) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec11169_2319_1_2004 m) (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_2461 sa i))))) (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1386 Bool.false (nat_lit 4) (ec11169_2319_1_2515 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_79 sa)) (ec11169_2319_1_1940 sa C) ec11169_2319_1_900 ec11169_2319_1_920 (ec11169_2319_1_2514 sa C i m (ec11169_2319_1_79 sa) ec11169_2319_1_881 (nat_lit 1048576) (ec11169_2319_1_2506 sa C i m ec11169_2319_1_317 (ec11169_2319_1_79 sa) (ec11169_2319_1_2162 C m) (ec11169_2319_1_2748 sa C i m))) (ec11169_2319_1_2742 sa C i m) (ec11169_2319_1_1933 sa C (ec11169_2319_1_79 sa) (ec11169_2319_1_966 sa C (ec11169_2319_1_163 sa) (ec11169_2319_1_572 C) (ec11169_2319_1_1938 sa C))).1))) (ec11169_2319_1_2517 sa C i m ec11169_2319_1_1469 ec11169_2319_1_1547 Bool.false Bool.true (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1459 Bool.false (nat_lit 327679) (ec11169_2319_1_2515 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2319_1_545 C)) (ec11169_2319_1_1940 sa C) ec11169_2319_1_1148 ec11169_2319_1_920 (ec11169_2319_1_2514 sa C i m (ec11169_2319_1_545 C) ec11169_2319_1_1118 (nat_lit 1048576) (ec11169_2319_1_2506 sa C i m ec11169_2319_1_681 (ec11169_2319_1_545 C) (ec11169_2319_1_2475 sa C i m) (ec11169_2319_1_2690 sa C i m))) (ec11169_2319_1_2742 sa C i m) (ec11169_2319_1_1933 sa C (ec11169_2319_1_545 C) (ec11169_2319_1_1945 sa C (ec11169_2319_1_163 sa) (ec11169_2319_1_572 C) (ec11169_2319_1_1938 sa C))).1)) (ec11169_2319_1_2510 sa C i m ec11169_2319_1_1529 Bool.true (nat_lit 5242879) (ec11169_2319_1_2516 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2319_1_150 sa)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_79 sa) ec11169_2319_1_255) ec11169_2319_1_1069 ec11169_2319_1_1298 (ec11169_2319_1_2514 sa C i m (ec11169_2319_1_150 sa) ec11169_2319_1_1018 (nat_lit 65536) (ec11169_2319_1_2506 sa C i m ec11169_2319_1_593 (ec11169_2319_1_150 sa) (ec11169_2319_1_2391 sa C i m) (ec11169_2319_1_2718 sa C i m))) (ec11169_2319_1_2511 sa C i m (ec11169_2319_1_79 sa) ec11169_2319_1_255 ec11169_2319_1_890 ec11169_2319_1_809 (ec11169_2319_1_2505 sa C i m ec11169_2319_1_317 (ec11169_2319_1_79 sa) (ec11169_2319_1_2162 C m) (ec11169_2319_1_2748 sa C i m)) (ec11169_2319_1_2774 sa C i m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_79 sa)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)).1))))

private theorem ec11169_2319_1_3088 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1735 ec11169_2319_1_1623) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2983 sa C B₀ i m (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1606 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2556 sa C B₀ i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1421 ec11169_2319_1_1050 (ec11169_2319_1_2559 sa C B₀ i m (ec11169_2319_1_2004 m) ec11169_2319_1_1417 (nat_lit 5) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_902 (ec11169_2319_1_2004 m) (ec11169_2319_1_2525 sa C B₀ i m) (ec11169_2319_1_2694 sa C B₀ i m))) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m) (ec11169_2319_1_2833 sa C B₀ i m)) (ec11169_2319_1_2518 m)))

private theorem ec11169_2319_1_3089 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1629 ec11169_2319_1_1808) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1629 ec11169_2319_1_1808 Bool.true Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1609 Bool.true (nat_lit 22517998136852479) (ec11169_2319_1_2553 sa C B₀ i m (ec11169_2319_1_686 B₀) (ec11169_2319_1_2040 i) ec11169_2319_1_1221 ec11169_2319_1_1314 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_581 (ec11169_2319_1_686 B₀) (ec11169_2319_1_2385 C B₀ m) (ec11169_2319_1_2789 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_733 (ec11169_2319_1_2040 i) (ec11169_2319_1_2424 C B₀ i m) (ec11169_2319_1_2750 sa C B₀ i m)) (ec11169_2319_1_710 B₀ (nat_lit 0) (ec11169_2319_1_2040 i) (ec11169_2319_1_714 B₀ (nat_lit 0) (ec11169_2319_1_2005 i) (ec11169_2319_1_2251 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_2987 sa C B₀ i m)

private theorem ec11169_2319_1_3091 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1866 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1848 ec11169_2319_1_1866) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1848 ec11169_2319_1_1866 Bool.true Bool.false (ec11169_2319_1_3089 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3092 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1735 ec11169_2319_1_1623) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2997 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1606 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2037 m) (ec11169_2319_1_2026 m) ec11169_2319_1_1421 ec11169_2319_1_1050 (ec11169_2319_1_2580 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2004 m) ec11169_2319_1_1417 (nat_lit 5) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_902 (ec11169_2319_1_2004 m) (ec11169_2319_1_2532 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2695 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m) (ec11169_2319_1_2842 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2518 m)))

private theorem ec11169_2319_1_3095 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1629 ec11169_2319_1_1808) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1629 ec11169_2319_1_1808 Bool.true Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1609 Bool.true (nat_lit 22517998136852479) (ec11169_2319_1_2582 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) (ec11169_2319_1_2040 i) ec11169_2319_1_1221 ec11169_2319_1_1314 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_581 (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) (ec11169_2319_1_2394 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2792 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_733 (ec11169_2319_1_2040 i) (ec11169_2319_1_2447 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2755 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1983 K ec_h0 ec_h1 Q (nat_lit 0) (ec11169_2319_1_2040 i) (ec11169_2319_1_1991 K ec_h0 ec_h1 Q (nat_lit 0) (ec11169_2319_1_2005 i) (ec11169_2319_1_2348 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (ec11169_2319_1_3002 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3096 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1782 ec11169_2319_1_1746) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1782 ec11169_2319_1_1746 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1780 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2556 sa C B₀ i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_1663 ec11169_2319_1_1371 (ec11169_2319_1_2558 sa C B₀ i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1396 ec11169_2319_1_1254 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_885 (ec11169_2319_1_150 sa) (ec11169_2319_1_2520 sa C B₀ i m) (ec11169_2319_1_2706 sa C B₀ i m)) (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_633 (ec11169_2319_1_2005 i) (ec11169_2319_1_2397 C B₀ m) (ec11169_2319_1_2777 sa C B₀ i m))) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_839 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2492 C B₀ i m) (ec11169_2319_1_2717 sa C B₀ i m)) (ec11169_2319_1_2386 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_3025 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3097 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1866 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1848 ec11169_2319_1_1866) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1848 ec11169_2319_1_1866 Bool.true Bool.false (ec11169_2319_1_3095 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3103 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1782 ec11169_2319_1_1746) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1782 ec11169_2319_1_1746 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1780 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2061 sa i) (ec11169_2319_1_2056 sa i) ec11169_2319_1_1663 ec11169_2319_1_1371 (ec11169_2319_1_2577 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i) ec11169_2319_1_1396 ec11169_2319_1_1254 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_885 (ec11169_2319_1_150 sa) (ec11169_2319_1_2530 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2707 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_633 (ec11169_2319_1_2005 i) (ec11169_2319_1_2409 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2780 K ec_h0 ec_h1 Q sa C i m))) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_839 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2499 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2719 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2448 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_3041 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3108 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1559 ec11169_2319_1_1806) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1559 ec11169_2319_1_1806 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1538 Bool.false (nat_lit 1717986918399) (ec11169_2319_1_2556 sa C B₀ i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1089 ec11169_2319_1_1296 (ec11169_2319_1_2834 sa C B₀ i m) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_692 ec11169_2319_1_66 (ec11169_2319_1_2417 C B₀ i m) (ec11169_2319_1_2760 sa C B₀ i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec11169_2319_1_3033 sa C B₀ i m)

private theorem ec11169_2319_1_3114 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1685 ec11169_2319_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1685 ec11169_2319_1_1818 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1679 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2556 sa C B₀ i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1366 ec11169_2319_1_1352 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_834 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2476 C B₀ i m) (ec11169_2319_1_2725 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_798 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2456 C B₀ i m) (ec11169_2319_1_2735 sa C B₀ i m)) (ec11169_2319_1_2043 C m))) (ec11169_2319_1_3088 sa C B₀ i m)

private theorem ec11169_2319_1_3116 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1559 ec11169_2319_1_1806) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1559 ec11169_2319_1_1806 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1538 Bool.false (nat_lit 1717986918399) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_615 ec11169_2319_1_66 ec11169_2319_1_1089 ec11169_2319_1_1296 (ec11169_2319_1_2841 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_692 ec11169_2319_1_66 (ec11169_2319_1_2446 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2763 K ec_h0 ec_h1 Q sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec11169_2319_1_3050 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3124 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1685 ec11169_2319_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1685 ec11169_2319_1_1818 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1679 Bool.false (nat_lit 68719476735) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2014 C m) (ec11169_2319_1_2030 C m) ec11169_2319_1_1366 ec11169_2319_1_1352 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_834 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2487 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2727 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_798 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2468 K ec_h0 ec_h1 Q C i m) (ec11169_2319_1_2738 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2043 C m))) (ec11169_2319_1_3092 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3131 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1542 ec11169_2319_1_1827) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1542 ec11169_2319_1_1827 Bool.false Bool.false (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1520 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2556 sa C B₀ i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1242 ec11169_2319_1_1164 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_605 ec11169_2319_1_65 (ec11169_2319_1_2392 C B₀ m) (ec11169_2319_1_2782 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m) (ec11169_2319_1_2813 sa C B₀ i m)) ec11169_2319_1_582)) (ec11169_2319_1_3075 sa C B₀ i m)

private theorem ec11169_2319_1_3133 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1841 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1862 ec11169_2319_1_1841) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1862 ec11169_2319_1_1841 Bool.false Bool.false (ec11169_2319_1_3131 sa C B₀ i m)

private theorem ec11169_2319_1_3137 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1715 ec11169_2319_1_1752) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3039 sa C B₀ i m (ec11169_2319_1_2945 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3140 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1542 ec11169_2319_1_1827) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1542 ec11169_2319_1_1827 Bool.false Bool.false (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1520 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_65 ec11169_2319_1_354 ec11169_2319_1_1242 ec11169_2319_1_1164 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_605 ec11169_2319_1_65 (ec11169_2319_1_2405 K ec_h0 ec_h1 Q C m) (ec11169_2319_1_2786 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m) (ec11169_2319_1_2820 K ec_h0 ec_h1 Q sa C i m)) ec11169_2319_1_582)) (ec11169_2319_1_3080 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3141 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1841 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1862 ec11169_2319_1_1841) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1862 ec11169_2319_1_1841 Bool.false Bool.false (ec11169_2319_1_3140 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3143 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1715 ec11169_2319_1_1752) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3055 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2970 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3150 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1753 ec11169_2319_1_1843) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2988 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3082 sa C i m a)

private theorem ec11169_2319_1_3152 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_1904 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add ec11169_2319_1_1879 ec11169_2319_1_1904) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_2517 sa C i m ec11169_2319_1_1879 ec11169_2319_1_1904 Bool.true Bool.true (ec11169_2319_1_3150 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3154 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1635 ec11169_2319_1_1832) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1635 ec11169_2319_1_1832 Bool.false Bool.true (ec11169_2319_1_2552 sa C B₀ i m ec11169_2319_1_1618 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2557 sa C B₀ i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1157 ec11169_2319_1_1397 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m) (ec11169_2319_1_2813 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_885 (ec11169_2319_1_150 sa) (ec11169_2319_1_2520 sa C B₀ i m) (ec11169_2319_1_2706 sa C B₀ i m)) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3137 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3155 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1873 ec11169_2319_1_1851) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1873 ec11169_2319_1_1851 Bool.true Bool.false (ec11169_2319_1_3154 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3162 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1635 ec11169_2319_1_1832) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1635 ec11169_2319_1_1832 Bool.false Bool.true (ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1618 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2581 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_354 (ec11169_2319_1_150 sa) ec11169_2319_1_1157 ec11169_2319_1_1397 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m) (ec11169_2319_1_2820 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_885 (ec11169_2319_1_150 sa) (ec11169_2319_1_2530 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2707 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_1892 sa))) (ec11169_2319_1_3143 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3163 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1873 ec11169_2319_1_1851) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1873 ec11169_2319_1_1851 Bool.true Bool.false (ec11169_2319_1_3162 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)

private theorem ec11169_2319_1_3178 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1848 ec11169_2319_1_1866) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3091 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3114 sa C B₀ i m)

private theorem ec11169_2319_1_3179 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1848 ec11169_2319_1_1866) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) ↦ ec11169_2319_1_3097 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3124 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3182 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1862 ec11169_2319_1_1841) (Bool.or Bool.false Bool.false) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_3133 sa C B₀ i m (ec11169_2319_1_3108 sa C B₀ i m)

private theorem ec11169_2319_1_3183 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) ec11169_2319_1_1900 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1893 ec11169_2319_1_1900) (Bool.or Bool.false Bool.true) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m ec11169_2319_1_1893 ec11169_2319_1_1900 Bool.false Bool.true (ec11169_2319_1_3182 sa C B₀ i m)

private theorem ec11169_2319_1_3186 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1862 ec11169_2319_1_1841) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_3141 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3116 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3187 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1900 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1893 ec11169_2319_1_1900) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1893 ec11169_2319_1_1900 Bool.false Bool.true (ec11169_2319_1_3186 K ec_h0 ec_h1 Q sa C i m)

private theorem ec11169_2319_1_3188 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1873 ec11169_2319_1_1851) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3155 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3096 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3190 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1873 ec11169_2319_1_1851) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3163 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3103 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3204 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add ec11169_2319_1_1893 ec11169_2319_1_1900) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3183 sa C B₀ i m (ec11169_2319_1_3188 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3205 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add ec11169_2319_1_1893 ec11169_2319_1_1900) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3187 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3190 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3209 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_203 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2471 C m

private theorem ec11169_2319_1_3212 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2245 C m

private theorem ec11169_2319_1_3213 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2296 C m

private theorem ec11169_2319_1_3214 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2194 C m

private theorem ec11169_2319_1_3215 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2317 C m

private theorem ec11169_2319_1_3216 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) ec11169_2319_1_25 ec11169_2319_1_393 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2472 C m

private theorem ec11169_2319_1_3221 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2267 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec11169_2319_1_2272 C m

private theorem ec11169_2319_1_3223 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) ec11169_2319_1_114 (ec11169_2319_1_2146 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2458 C m

private theorem ec11169_2319_1_3225 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_157 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2562 C m

private theorem ec11169_2319_1_3226 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2260 C m

private theorem ec11169_2319_1_3229 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2322 C m

private theorem ec11169_2319_1_3232 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) ec11169_2319_1_127 ec11169_2319_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_376) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2326 C m

private theorem ec11169_2319_1_3233 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2312 C m

private theorem ec11169_2319_1_3234 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_200 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2649 C m

private theorem ec11169_2319_1_3235 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_152 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2294 C m

private theorem ec11169_2319_1_3236 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2330 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec11169_2319_1_2336 C m

private theorem ec11169_2319_1_3237 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) ec11169_2319_1_23 (ec11169_2319_1_2167 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2465 C m

private theorem ec11169_2319_1_3238 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2158 C m

private theorem ec11169_2319_1_3239 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2309 C m

private theorem ec11169_2319_1_3241 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_157 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2263 C m

private theorem ec11169_2319_1_3242 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2261 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec11169_2319_1_2271 C m

private theorem ec11169_2319_1_3243 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2270 C m

private theorem ec11169_2319_1_3244 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec11169_2319_1_2183 C m

private theorem ec11169_2319_1_3245 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2247 C m

private theorem ec11169_2319_1_3247 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m)) (ec11169_2319_1_2102 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 ec11169_2319_1_77) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2420 C m

private theorem ec11169_2319_1_3248 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2209 C m

private theorem ec11169_2319_1_3249 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2293 C m

private theorem ec11169_2319_1_3251 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) ec11169_2319_1_106 (ec11169_2319_1_2094 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2427 C m

private theorem ec11169_2319_1_3252 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2266 C m

private theorem ec11169_2319_1_3253 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2192 C m

private theorem ec11169_2319_1_3256 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_193 (ec11169_2319_1_2128 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2460 C m

private theorem ec11169_2319_1_3258 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m)) (ec11169_2319_1_2072 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_145 ec11169_2319_1_77) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2389 C m

private theorem ec11169_2319_1_3259 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2319_1_2033 C m) ec11169_2319_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_2319_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m))) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2139 C m

private theorem ec11169_2319_1_3260 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2289 C m

private theorem ec11169_2319_1_3264 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) ec11169_2319_1_6 ec11169_2319_1_425 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2537 C m

private theorem ec11169_2319_1_3266 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_156 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2292 C m

private theorem ec11169_2319_1_3267 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2180 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec11169_2319_1_2190 C m

private theorem ec11169_2319_1_3269 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_68 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2314 C m

private theorem ec11169_2319_1_3271 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec11169_2319_1_2096 C m) (ec11169_2319_1_2093 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2374 C m

private theorem ec11169_2319_1_3272 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2159 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2159 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2159 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec11169_2319_1_2169 C m

private theorem ec11169_2319_1_3276 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) ec11169_2319_1_109 (ec11169_2319_1_2100 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2429 C m

private theorem ec11169_2319_1_3277 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec11169_2319_1_2311 C m

private theorem ec11169_2319_1_3279 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) ec11169_2319_1_127 ec11169_2319_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_324) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2284 C m

private theorem ec11169_2319_1_3280 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_68 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2320 C m

private theorem ec11169_2319_1_3281 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2316 C m

private theorem ec11169_2319_1_3282 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) ec11169_2319_1_74 (ec11169_2319_1_2147 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2459 C m

private theorem ec11169_2319_1_3284 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_145 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2200 C m

private theorem ec11169_2319_1_3285 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2303 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2319 C m

private theorem ec11169_2319_1_3287 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_157 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2257 C m

private theorem ec11169_2319_1_3288 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2308 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2323 C m

private theorem ec11169_2319_1_3289 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_200 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2327 C m

private theorem ec11169_2319_1_3290 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec11169_2319_1_2001 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec11169_2319_1_2001 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2041 C m

private theorem ec11169_2319_1_3291 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2290 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2321 C m

private theorem ec11169_2319_1_3292 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) ec11169_2319_1_91 (ec11169_2319_1_2151 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2481 C m

private theorem ec11169_2319_1_3294 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2080 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2075 C m)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2287 C m

private theorem ec11169_2319_1_3295 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2269 C m

private theorem ec11169_2319_1_3297 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2328 C m

private theorem ec11169_2319_1_3299 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) ec11169_2319_1_107 ec11169_2319_1_840 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2536 C m

private theorem ec11169_2319_1_3301 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) ec11169_2319_1_26 ec11169_2319_1_430 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2538 C m

private theorem ec11169_2319_1_3304 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) ec11169_2319_1_89 ec11169_2319_1_849 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2367 C m

private theorem ec11169_2319_1_3305 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_194 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2262 C m

private theorem ec11169_2319_1_3306 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_311 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2684 C m

private theorem ec11169_2319_1_3308 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_194 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2265 C m

private theorem ec11169_2319_1_3309 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_203 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2173 C m

private theorem ec11169_2319_1_3311 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_156 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2298 C m

private theorem ec11169_2319_1_3312 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2198 C m) ec11169_2319_1_77 (ec11169_2319_1_2079 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2388 C m

private theorem ec11169_2319_1_3313 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) ec11169_2319_1_25 ec11169_2319_1_684 :=
  fun (C m : Nat) ↦ ec11169_2319_1_2496 C m

private theorem ec11169_2319_1_3314 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2261 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2279 C m

private theorem ec11169_2319_1_3315 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_194 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2563 C m

private theorem ec11169_2319_1_3317 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_311 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2300 C m

private theorem ec11169_2319_1_3318 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2180 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2186 C m

private theorem ec11169_2319_1_3320 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_311 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2291 C m

private theorem ec11169_2319_1_3321 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2337 C m

private theorem ec11169_2319_1_3322 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2290 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec11169_2319_1_2318 C m

private theorem ec11169_2319_1_3324 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_203 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2175 C m

private theorem ec11169_2319_1_3325 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714464768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714464768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_82 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2164 C m

private theorem ec11169_2319_1_3327 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_152 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2307 C m

private theorem ec11169_2319_1_3328 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) ec11169_2319_1_127 ec11169_2319_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2330 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_127) (Nat.mul n ec11169_2319_1_277) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2339 C m

private theorem ec11169_2319_1_3330 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_200 d) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2332 C m

private theorem ec11169_2319_1_3331 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2319_1_145 (ec11169_2319_1_2240 C m) ec11169_2319_1_77 (ec11169_2319_1_2097 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2418 C m

private theorem ec11169_2319_1_3332 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2261 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2261 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec11169_2319_1_2274 C m

private theorem ec11169_2319_1_3334 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_82 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2396 C m

private theorem ec11169_2319_1_3335 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2174 C m

private theorem ec11169_2319_1_3336 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_78 (ec11169_2319_1_2172 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2708 C i m

private theorem ec11169_2319_1_3337 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_466 (ec11169_2319_1_2399 C i m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2687 C i m

private theorem ec11169_2319_1_3338 :
    ∀ (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) ec11169_2319_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_515 (nat_lit 1)) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2714 C i m

private theorem ec11169_2319_1_3339 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_312 (ec11169_2319_1_2355 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2700 C i m

private theorem ec11169_2319_1_3340 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_188 (ec11169_2319_1_2315 C m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2705 C i m

private theorem ec11169_2319_1_3341 :
    ∀ (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_515 d) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2430 C i m

private theorem ec11169_2319_1_3343 :
    ∀ (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2437 C i m

private theorem ec11169_2319_1_3344 :
    ∀ (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2440 C i m

private theorem ec11169_2319_1_3345 :
    ∀ (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.add k l) Bool.true :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2438 C i m

private theorem ec11169_2319_1_3346 :
    ∀ (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) (ec11169_2319_1_2096 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_515 ec11169_2319_1_312) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2701 C i m

private theorem ec11169_2319_1_3349 :
    ∀ (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2431 C i m

private theorem ec11169_2319_1_3350 :
    ∀ (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.add k l) (Bool.or s t) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2441 C i m

private theorem ec11169_2319_1_3351 :
    ∀ (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_515 d) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2432 C i m

private theorem ec11169_2319_1_3352 :
    ∀ (C i m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2436 C i m

private theorem ec11169_2319_1_3353 :
    ∀ (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2433 C i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2433 C i m) (Nat.add k l) Bool.false :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2439 C i m

private theorem ec11169_2319_1_3355 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) ec11169_2319_1_615 ec11169_2319_1_844 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2319_1_615) (Nat.mul n ec11169_2319_1_844) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2521 sa C i m

private theorem ec11169_2319_1_3356 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2511 sa C i m

private theorem ec11169_2319_1_3357 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2319_1_736 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2506 sa C i m

private theorem ec11169_2319_1_3358 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2319_1_2504 sa C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add k l) Bool.true :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2516 sa C i m

private theorem ec11169_2319_1_3359 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_628 (ec11169_2319_1_2449 sa C i m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2710 sa C i m

private theorem ec11169_2319_1_3360 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2510 sa C i m

private theorem ec11169_2319_1_3361 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) ec11169_2319_1_474 (ec11169_2319_1_2340 sa C m) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2741 sa C i m

private theorem ec11169_2319_1_3362 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) ec11169_2319_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 ec11169_2319_1_197) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2758 sa C i m

private theorem ec11169_2319_1_3363 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2504 sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2517 sa C i m

private theorem ec11169_2319_1_3364 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2319_1_736 d) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2505 sa C i m

private theorem ec11169_2319_1_3365 :
    ∀ (C i m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast i) (@Nat.cast Real Real.instNatCast (ec11169_2319_1_2047 C m)) :=
  fun (C i m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec11169_2319_1_2047 C m) i h).1

private theorem ec11169_2319_1_3366 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT ec11169_2319_1_248 (ec11169_2319_1_2005 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2728 K ec_h0 ec_h1 Q sa C B₀ i genericMarker

private theorem ec11169_2319_1_3367 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2360 K ec_h0 ec_h1 Q sa C B₀ i genericMarker

private theorem ec11169_2319_1_3368 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) ↦ ec11169_2319_1_2346 K ec_h0 ec_h1 Q sa C B₀ i genericMarker

private theorem ec11169_2319_1_3369 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_3333 C m)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2319_1_37 i) (ec11169_2319_1_3333 C m) (ec11169_2319_1_3365 C i m h) (ec11169_2319_1_1946 sa C (ec11169_2319_1_37 i) (ec11169_2319_1_1941 sa C) (ec11169_2319_1_1936 sa C (nat_lit 3) (ec11169_2319_1_37 i) (ec11169_2319_1_2170 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))

private theorem ec11169_2319_1_3370 :
    ∀ (C i m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_2033 C m) :=
  fun (C i m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ ec11169_2319_1_2076 C m (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2319_1_3254 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec11169_2319_1_3316 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec11169_2319_1_2134 C m).2 (ec11169_2319_1_2044 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3333 C m) (ec11169_2319_1_3316 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_37 i) (ec11169_2319_1_3333 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1 (ec11169_2319_1_3365 C i m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec11169_2319_1_3333 C m) (ec11169_2319_1_3316 C m) (ec11169_2319_1_2063 C m))))

private theorem ec11169_2319_1_3371 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_3227 C m)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2319_1_1957 i) (ec11169_2319_1_3227 C m) (ec11169_2319_1_3369 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h) (ec11169_2319_1_3368 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)

private theorem ec11169_2319_1_3372 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3227 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_1957 i) (ec11169_2319_1_3227 C m) (ec11169_2319_1_3367 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (ec11169_2319_1_3369 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h)

private theorem ec11169_2319_1_3373 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3286 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3227 C m) (ec11169_2319_1_3286 C m) (ec11169_2319_1_3372 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h) (ec11169_2319_1_3271 C m)

private theorem ec11169_2319_1_3374 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_2319_1_3254 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec11169_2319_1_3270 C m)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ ec11169_2319_1_131 (ec11169_2319_1_3254 C m) (ec11169_2319_1_3270 C m) (ec11169_2319_1_3370 C i m h) (ec11169_2319_1_295 (ec11169_2319_1_2198 C m) (Nat.add ec11169_2319_1_825 ec11169_2319_1_648) (ec11169_2319_1_3254 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec11169_2319_1_3270 C m)) ec11169_2319_1_409 ec11169_2319_1_539 (ec11169_2319_1_3248 C m ec11169_2319_1_25 (ec11169_2319_1_3254 C m) ec11169_2319_1_393 (ec11169_2319_1_3312 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_3293 C m) (ec11169_2319_1_3270 C m) ec11169_2319_1_464 (nat_lit 2) (ec11169_2319_1_3284 C m ec11169_2319_1_77 (ec11169_2319_1_3270 C m) (ec11169_2319_1_2079 C m) (ec11169_2319_1_2202 C m))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3293 C m) ec11169_2319_1_825 ec11169_2319_1_648 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_3293 C m) (ec11169_2319_1_3254 C m) (ec11169_2319_1_3261 C m) ec11169_2319_1_386 ec11169_2319_1_631 (ec11169_2319_1_3284 C m ec11169_2319_1_25 (ec11169_2319_1_3254 C m) ec11169_2319_1_393 (ec11169_2319_1_3312 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_3293 C m) (ec11169_2319_1_3270 C m) ec11169_2319_1_127 ec11169_2319_1_481 ec11169_2319_1_345 (ec11169_2319_1_3258 C m) (ec11169_2319_1_3248 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2319_1_3216 C m))) (ec11169_2319_1_3290 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_3293 C m) ec11169_2319_1_127 (ec11169_2319_1_3270 C m) ec11169_2319_1_281 ec11169_2319_1_481 (ec11169_2319_1_3284 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2319_1_3216 C m)) (ec11169_2319_1_3258 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m) (Nat.add ec11169_2319_1_620 ec11169_2319_1_452) ec11169_2319_1_127 (ec11169_2319_1_3270 C m) ec11169_2319_1_172 (ec11169_2319_1_121 ec11169_2319_1_44) (ec11169_2319_1_3334 C m) (ec11169_2319_1_3325 C m ec11169_2319_1_44 (ec11169_2319_1_3270 C m) ec11169_2319_1_361 (ec11169_2319_1_3238 C m)) (nat_lit 124) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3219 C m) ec11169_2319_1_620 ec11169_2319_1_452 Bool.true Bool.true (ec11169_2319_1_3272 C m ec11169_2319_1_256 (ec11169_2319_1_3274 C m) ec11169_2319_1_315 ec11169_2319_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_3219 C m) ec11169_2319_1_127 ec11169_2319_1_207 (nat_lit 7378697628357903428616067) (ec11169_2319_1_3325 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431613714464768)) (ec11169_2319_1_2356 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_3219 C m) (ec11169_2319_1_3270 C m) ec11169_2319_1_301 (nat_lit 125) (ec11169_2319_1_2165 C m ec11169_2319_1_44 (ec11169_2319_1_3270 C m) ec11169_2319_1_361 (ec11169_2319_1_3238 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m) (Nat.add ec11169_2319_1_666 ec11169_2319_1_866) ec11169_2319_1_256 (ec11169_2319_1_3274 C m) (Nat.mul (nat_lit 7378697628357903428616067) ec11169_2319_1_327) (Nat.mul (nat_lit 125) ec11169_2319_1_463) (ec11169_2319_1_3295 C m ec11169_2319_1_127 ec11169_2319_1_327 (nat_lit 7378697628357903428616067) (ec11169_2319_1_3225 C m)) (ec11169_2319_1_3243 C m (ec11169_2319_1_3270 C m) ec11169_2319_1_463 (nat_lit 125) (ec11169_2319_1_3287 C m ec11169_2319_1_109 (ec11169_2319_1_3270 C m) (ec11169_2319_1_3231 C m) (ec11169_2319_1_3226 C m))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3300 C m) ec11169_2319_1_666 ec11169_2319_1_866 Bool.true Bool.true (ec11169_2319_1_3221 C m ec11169_2319_1_235 (ec11169_2319_1_3220 C m) ec11169_2319_1_383 ec11169_2319_1_488 (ec11169_2319_1_3243 C m ec11169_2319_1_127 ec11169_2319_1_283 (nat_lit 7378697628357903428616192) (ec11169_2319_1_3287 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431613714465768)) (ec11169_2319_1_2503 C m))) (ec11169_2319_1_3295 C m (ec11169_2319_1_3254 C m) ec11169_2319_1_414 (nat_lit 125) (ec11169_2319_1_3241 C m ec11169_2319_1_9 (ec11169_2319_1_3254 C m) ec11169_2319_1_440 (ec11169_2319_1_3276 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m) (Nat.add ec11169_2319_1_750 ec11169_2319_1_915) ec11169_2319_1_235 (ec11169_2319_1_3220 C m) (Nat.mul (nat_lit 7378697628357903428616192) ec11169_2319_1_324) (Nat.mul (nat_lit 125) ec11169_2319_1_371) (ec11169_2319_1_3279 C m (nat_lit 7378697628357903428616192) (ec11169_2319_1_3315 C m)) (ec11169_2319_1_3314 C m (ec11169_2319_1_3254 C m) ec11169_2319_1_371 (nat_lit 125) (ec11169_2319_1_3308 C m ec11169_2319_1_52 (ec11169_2319_1_3254 C m) ec11169_2319_1_406 (ec11169_2319_1_3251 C m))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3257 C m) ec11169_2319_1_750 ec11169_2319_1_915 Bool.true Bool.true (ec11169_2319_1_3332 C m ec11169_2319_1_698 Bool.true (nat_lit 65535) (ec11169_2319_1_3242 C m ec11169_2319_1_226 (ec11169_2319_1_3319 C m) ec11169_2319_1_429 ec11169_2319_1_535 (ec11169_2319_1_3314 C m ec11169_2319_1_127 ec11169_2319_1_334 (nat_lit 112589990667082268672) (ec11169_2319_1_3308 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431614271521268)) (ec11169_2319_1_2502 C m))) (ec11169_2319_1_2277 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_471 (nat_lit 125) (ec11169_2319_1_3305 C m ec11169_2319_1_106 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3283 C m) (ec11169_2319_1_3252 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m) (Nat.add ec11169_2319_1_642 ec11169_2319_1_706) ec11169_2319_1_226 (ec11169_2319_1_3319 C m) (Nat.mul (nat_lit 112589990667082268672) ec11169_2319_1_333) (Nat.mul (nat_lit 125) ec11169_2319_1_485) (ec11169_2319_1_3285 C m ec11169_2319_1_127 ec11169_2319_1_333 (nat_lit 112589990667082268672) (ec11169_2319_1_3235 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439850673316300756)) (ec11169_2319_1_3264 C m))) (ec11169_2319_1_3239 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_485 (nat_lit 125) (ec11169_2319_1_3327 C m ec11169_2319_1_74 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3268 C m) (ec11169_2319_1_3213 C m))) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3307 C m) ec11169_2319_1_642 ec11169_2319_1_706 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_3307 C m) ec11169_2319_1_233 (ec11169_2319_1_3286 C m) ec11169_2319_1_366 ec11169_2319_1_439 (ec11169_2319_1_3239 C m ec11169_2319_1_127 ec11169_2319_1_275 (nat_lit 450359962668329074688) (ec11169_2319_1_3327 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439850673316300756)) (ec11169_2319_1_3264 C m))) (ec11169_2319_1_3235 C m ec11169_2319_1_6 (ec11169_2319_1_3286 C m) ec11169_2319_1_425 (ec11169_2319_1_3282 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m) (Nat.add ec11169_2319_1_711 ec11169_2319_1_879) ec11169_2319_1_233 (ec11169_2319_1_3286 C m) (Nat.mul (nat_lit 450359962668329074688) ec11169_2319_1_277) (ec11169_2319_1_223 ec11169_2319_1_19) (ec11169_2319_1_3328 C m (nat_lit 450359962668329074688) (ec11169_2319_1_3234 C m)) (ec11169_2319_1_3289 C m ec11169_2319_1_19 (ec11169_2319_1_3286 C m) ec11169_2319_1_427 (ec11169_2319_1_3292 C m)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3296 C m) ec11169_2319_1_711 ec11169_2319_1_879 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_3296 C m) ec11169_2319_1_669 Bool.true (nat_lit 65535) (ec11169_2319_1_3236 C m ec11169_2319_1_211 (ec11169_2319_1_3224 C m) ec11169_2319_1_364 ec11169_2319_1_465 (ec11169_2319_1_3321 C m ec11169_2319_1_127 ec11169_2319_1_318 (nat_lit 6871947672551424) (ec11169_2319_1_3289 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439850673320755204)) (ec11169_2319_1_2571 C m))) (ec11169_2319_1_3330 C m ec11169_2319_1_91 (ec11169_2319_1_3224 C m) (ec11169_2319_1_3222 C m) (ec11169_2319_1_3297 C m)) (ec11169_2319_1_348 (ec11169_2319_1_3218 C m) (ec11169_2319_1_3224 C m) (ec11169_2319_1_348 (ec11169_2319_1_2005 i) (ec11169_2319_1_3218 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i) (Nat.add ec11169_2319_1_719 ec11169_2319_1_875) ec11169_2319_1_211 (ec11169_2319_1_2005 i) (Nat.mul (nat_lit 6871947672551424) ec11169_2319_1_259) (ec11169_2319_1_210 ec11169_2319_1_46) (ec11169_2319_1_2249 i (nat_lit 6871947672551424) (ec11169_2319_1_2527 i)) (ec11169_2319_1_2232 i ec11169_2319_1_46 (ec11169_2319_1_2005 i) ec11169_2319_1_387 (ec11169_2319_1_2395 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2225 i) ec11169_2319_1_719 ec11169_2319_1_875 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2225 i) ec11169_2319_1_661 Bool.true (nat_lit 65535) (ec11169_2319_1_2242 i ec11169_2319_1_240 (ec11169_2319_1_2040 i) ec11169_2319_1_360 ec11169_2319_1_476 (ec11169_2319_1_2239 i ec11169_2319_1_127 ec11169_2319_1_291 (nat_lit 104857600000) (ec11169_2319_1_2232 i (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27487790694662148)) (ec11169_2319_1_2474 i))) (ec11169_2319_1_2229 i ec11169_2319_1_76 (ec11169_2319_1_2040 i) (ec11169_2319_1_2081 i) (ec11169_2319_1_2234 i)) (ec11169_2319_1_2686 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_2242 i (ec11169_2319_1_2069 i) (ec11169_2319_1_2032 i) ec11169_2319_1_537 ec11169_2319_1_626 (ec11169_2319_1_2239 i (ec11169_2319_1_2040 i) ec11169_2319_1_497 (nat_lit 65536) (ec11169_2319_1_2232 i ec11169_2319_1_76 (ec11169_2319_1_2040 i) (ec11169_2319_1_2081 i) (ec11169_2319_1_2234 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2225 i) (ec11169_2319_1_2005 i) ec11169_2319_1_255 ec11169_2319_1_422 ec11169_2319_1_445 (ec11169_2319_1_2229 i ec11169_2319_1_46 (ec11169_2319_1_2005 i) ec11169_2319_1_387 (ec11169_2319_1_2395 i)) (ec11169_2319_1_2249 i (nat_lit 1048576) (ec11169_2319_1_2527 i))) (ec11169_2319_1_2046 i (ec11169_2319_1_2384 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec11169_2319_1_2005 i) (ec11169_2319_1_3218 C m) (ec11169_2319_1_3371 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec11169_2319_1_3218 C m) (ec11169_2319_1_3224 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_3227 C m) (ec11169_2319_1_3286 C m) (ec11169_2319_1_3294 C m)))))) (ec11169_2319_1_3236 C m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2319_1_3224 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_3286 C m) ec11169_2319_1_255) ec11169_2319_1_531 ec11169_2319_1_627 (ec11169_2319_1_3321 C m (ec11169_2319_1_3224 C m) ec11169_2319_1_504 (nat_lit 65536) (ec11169_2319_1_3289 C m ec11169_2319_1_91 (ec11169_2319_1_3224 C m) (ec11169_2319_1_3222 C m) (ec11169_2319_1_3297 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_3296 C m) (ec11169_2319_1_3286 C m) ec11169_2319_1_255 ec11169_2319_1_423 ec11169_2319_1_400 (ec11169_2319_1_3330 C m ec11169_2319_1_19 (ec11169_2319_1_3286 C m) ec11169_2319_1_427 (ec11169_2319_1_3292 C m)) (ec11169_2319_1_3328 C m (nat_lit 1048576) (ec11169_2319_1_3234 C m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_3286 C m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3286 C m) (ec11169_2319_1_3373 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_3307 C m) (ec11169_2319_1_3286 C m) (ec11169_2319_1_3240 C m) ec11169_2319_1_367 ec11169_2319_1_526 (ec11169_2319_1_3327 C m ec11169_2319_1_6 (ec11169_2319_1_3286 C m) ec11169_2319_1_425 (ec11169_2319_1_3282 C m)) (ec11169_2319_1_3285 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_500 (nat_lit 500) (ec11169_2319_1_3235 C m ec11169_2319_1_74 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3268 C m) (ec11169_2319_1_3213 C m))) (ec11169_2319_1_3259 C m)))))) (ec11169_2319_1_3332 C m ec11169_2319_1_893 Bool.true (nat_lit 124) (ec11169_2319_1_3242 C m (ec11169_2319_1_2098 C m) (ec11169_2319_1_2068 C m) ec11169_2319_1_514 ec11169_2319_1_650 (ec11169_2319_1_3314 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_483 (nat_lit 65536) (ec11169_2319_1_3308 C m ec11169_2319_1_106 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3283 C m) (ec11169_2319_1_3252 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_3257 C m) (ec11169_2319_1_3254 C m) ec11169_2319_1_255 ec11169_2319_1_419 ec11169_2319_1_396 (ec11169_2319_1_3305 C m ec11169_2319_1_52 (ec11169_2319_1_3254 C m) ec11169_2319_1_406 (ec11169_2319_1_3251 C m)) (ec11169_2319_1_3279 C m (nat_lit 1048576) (ec11169_2319_1_3315 C m))) (ec11169_2319_1_2181 C m)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_3300 C m) ec11169_2319_1_828 Bool.true (nat_lit 124) (ec11169_2319_1_3221 C m (ec11169_2319_1_3254 C m) (ec11169_2319_1_3261 C m) ec11169_2319_1_420 ec11169_2319_1_637 (ec11169_2319_1_3287 C m ec11169_2319_1_9 (ec11169_2319_1_3254 C m) ec11169_2319_1_440 (ec11169_2319_1_3276 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_3300 C m) (ec11169_2319_1_3270 C m) ec11169_2319_1_127 ec11169_2319_1_458 ec11169_2319_1_327 (ec11169_2319_1_3241 C m ec11169_2319_1_109 (ec11169_2319_1_3270 C m) (ec11169_2319_1_3231 C m) (ec11169_2319_1_3226 C m)) (ec11169_2319_1_3225 C m)) (ec11169_2319_1_3290 C m)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_3219 C m) ec11169_2319_1_329 Bool.true (nat_lit 7378697628357903428615941) (ec11169_2319_1_3272 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_3219 C m)) (ec11169_2319_1_3334 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec11169_2319_1_3375 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m) (Nat.add ec11169_2319_1_1879 ec11169_2319_1_1904) (ec11169_2319_1_3152 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3363 sa C i m ec11169_2319_1_1871 ec11169_2319_1_1863 Bool.true Bool.true (ec11169_2319_1_2946 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m (ec11169_2319_1_3363 sa C i m ec11169_2319_1_1461 ec11169_2319_1_1601 Bool.false Bool.true (ec11169_2319_1_3360 sa C i m ec11169_2319_1_1455 Bool.false (nat_lit 22517998136852479) (ec11169_2319_1_2513 sa C i m (ec11169_2319_1_3303 C m) (ec11169_2319_1_3230 C m) ec11169_2319_1_901 ec11169_2319_1_1166 (ec11169_2319_1_3357 sa C i m ec11169_2319_1_372 (ec11169_2319_1_3303 C m) (ec11169_2319_1_3348 sa C m) (ec11169_2319_1_3361 sa C i m)) (ec11169_2319_1_3364 sa C i m ec11169_2319_1_690 (ec11169_2319_1_3230 C m) (ec11169_2319_1_2482 sa C i m)
    (ec11169_2319_1_2508 sa C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_3228 C m) (ec11169_2319_1_3298 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec11169_2319_1_3228 C m) (ec11169_2319_1_2030 C m) (ec11169_2319_1_3298 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec11169_2319_1_3270 C m) (ec11169_2319_1_3246 C m) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec11169_2319_1_3246 C m) ec11169_2319_1_143).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3246 C m) (ec11169_2319_1_2024 C m (ec11169_2319_1_2246 C m (ec11169_2319_1_3370 C i m h)))))) (ec11169_2319_1_2043 C m))))) (ec11169_2319_1_3360 sa C i m ec11169_2319_1_1585 Bool.true (nat_lit 343597383679) (ec11169_2319_1_3358 sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2319_1_3262 sa i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_3326 sa i) ec11169_2319_1_255) ec11169_2319_1_1124 ec11169_2319_1_1360 (ec11169_2319_1_2514 sa C i m (ec11169_2319_1_3262 sa i) ec11169_2319_1_1086 (nat_lit 65536) (ec11169_2319_1_3357 sa C i m ec11169_2319_1_628 (ec11169_2319_1_3262 sa i) (ec11169_2319_1_2449 sa C i m) (ec11169_2319_1_2703 sa C i m))) (ec11169_2319_1_3356 sa C i m (ec11169_2319_1_3326 sa i) ec11169_2319_1_255 ec11169_2319_1_984 ec11169_2319_1_809 (ec11169_2319_1_3364 sa C i m ec11169_2319_1_552
    (ec11169_2319_1_3326 sa i) (ec11169_2319_1_2369 sa C i m) (ec11169_2319_1_2724 sa C i m)) (ec11169_2319_1_2774 sa C i m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_3326 sa i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3326 sa i) (ec11169_2319_1_2723 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))))) (ec11169_2319_1_3020 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3363 sa C i m ec11169_2319_1_1580 ec11169_2319_1_1600 Bool.true Bool.false (ec11169_2319_1_3360 sa C i m ec11169_2319_1_1571 Bool.true (nat_lit 22517998136852479) (ec11169_2319_1_3358 sa C i m (ec11169_2319_1_3273 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_3303 C m) ec11169_2319_1_644) ec11169_2319_1_1056 ec11169_2319_1_1356 (ec11169_2319_1_3357 sa C i m ec11169_2319_1_609 (ec11169_2319_1_3273 C m) (ec11169_2319_1_3354 sa C i m) (ec11169_2319_1_3359 sa C i m)) (ec11169_2319_1_3356 sa C i m (ec11169_2319_1_3303 C m) ec11169_2319_1_644 ec11169_2319_1_903 ec11169_2319_1_878 (ec11169_2319_1_3364 sa C i m ec11169_2319_1_372 (ec11169_2319_1_3303 C m) (ec11169_2319_1_3348 sa C m) (ec11169_2319_1_3361 sa C i m)) (ec11169_2319_1_3355 sa C i m (nat_lit 1) (ec11169_2319_1_3362 sa C i m))) (ec11169_2319_1_131 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3228 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)
    (Nat.add ec11169_2319_1_305 ec11169_2319_1_577) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3302 C m) (nat_lit 0) (ec11169_2319_1_134 ec11169_2319_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2319_1_3265 C m)) (ec11169_2319_1_3280 C m ec11169_2319_1_23 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3329 C m) (ec11169_2319_1_3215 C m)) (nat_lit 499) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3265 C m) ec11169_2319_1_305 ec11169_2319_1_577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_3265 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2319_1_3286 C m) (nat_lit 0) ec11169_2319_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_3265 C m)) (ec11169_2319_1_3269 C m (nat_lit 1) (ec11169_2319_1_3286 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004)) (ec11169_2319_1_3237 C m)) (ec11169_2319_1_3373 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_3265 C m) (ec11169_2319_1_3286 C m) (ec11169_2319_1_3240 C m) ec11169_2319_1_180 ec11169_2319_1_435 (ec11169_2319_1_3280 C m (nat_lit 1) (ec11169_2319_1_3286 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004)) (ec11169_2319_1_3237 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_3265 C m) (ec11169_2319_1_3302 C m) ec11169_2319_1_271
    (nat_lit 500) (ec11169_2319_1_3269 C m ec11169_2319_1_23 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3329 C m) (ec11169_2319_1_3215 C m))) (ec11169_2319_1_3259 C m)))) (ec11169_2319_1_295 (ec11169_2319_1_2240 C m) (Nat.add ec11169_2319_1_855 ec11169_2319_1_648) (ec11169_2319_1_3302 C m) (ec11169_2319_1_3263 C m) ec11169_2319_1_409 ec11169_2319_1_539 (ec11169_2319_1_3245 C m ec11169_2319_1_25 (ec11169_2319_1_3302 C m) ec11169_2319_1_684 (ec11169_2319_1_3331 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2319_1_3275 C m) (ec11169_2319_1_3228 C m) ec11169_2319_1_464 (nat_lit 2) (ec11169_2319_1_3212 C m ec11169_2319_1_77 (ec11169_2319_1_3228 C m) (ec11169_2319_1_2097 C m) (ec11169_2319_1_2244 C m))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3275 C m) ec11169_2319_1_855 ec11169_2319_1_648 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_3275 C m) (ec11169_2319_1_3302 C m) (ec11169_2319_1_3310 C m) ec11169_2319_1_386 ec11169_2319_1_671 (ec11169_2319_1_3212 C m ec11169_2319_1_25 (ec11169_2319_1_3302 C m) ec11169_2319_1_684 (ec11169_2319_1_3331 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_3275 C m) (ec11169_2319_1_3228 C m) ec11169_2319_1_644 ec11169_2319_1_481 ec11169_2319_1_411 (ec11169_2319_1_3247 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2319_1_3275 C m) ec11169_2319_1_615 ec11169_2319_1_345 (nat_lit 1) (ec11169_2319_1_3245 C m
    (nat_lit 1) ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2319_1_3313 C m)))) (ec11169_2319_1_3374 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2319_1_3275 C m) ec11169_2319_1_615 (ec11169_2319_1_3228 C m) ec11169_2319_1_281 ec11169_2319_1_481 (ec11169_2319_1_3212 C m (nat_lit 1) ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2319_1_3313 C m)) (ec11169_2319_1_3247 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m) (Nat.add ec11169_2319_1_709 ec11169_2319_1_956) ec11169_2319_1_615 (ec11169_2319_1_3228 C m) (ec11169_2319_1_221 ec11169_2319_1_51) (ec11169_2319_1_218 ec11169_2319_1_89) (ec11169_2319_1_3324 C m ec11169_2319_1_51 ec11169_2319_1_615 ec11169_2319_1_401 (ec11169_2319_1_3304 C m)) (ec11169_2319_1_3309 C m ec11169_2319_1_89 (ec11169_2319_1_3228 C m) ec11169_2319_1_849 (ec11169_2319_1_3335 C m)) (nat_lit 19) ((by decide +kernel)) Bool.true (ec11169_2319_1_3253 C m ec11169_2319_1_709 ec11169_2319_1_956 Bool.true Bool.true (ec11169_2319_1_3244 C m ec11169_2319_1_658 Bool.true (nat_lit 1) (ec11169_2319_1_3267 C m ec11169_2319_1_630 ec11169_2319_1_250 ec11169_2319_1_461 ec11169_2319_1_442 (ec11169_2319_1_3318 C m ec11169_2319_1_615 ec11169_2319_1_394 (nat_lit 10) (ec11169_2319_1_3309 C m ec11169_2319_1_51 ec11169_2319_1_615 ec11169_2319_1_401
    (ec11169_2319_1_3304 C m))) (ec11169_2319_1_3214 C m ec11169_2319_1_127 ec11169_2319_1_304 (nat_lit 7) (ec11169_2319_1_3209 C m)) ec11169_2319_1_1906)) (ec11169_2319_1_3253 C m ec11169_2319_1_747 ec11169_2319_1_509 Bool.true Bool.true (ec11169_2319_1_3244 C m ec11169_2319_1_689 Bool.true (nat_lit 9) (ec11169_2319_1_3267 C m ec11169_2319_1_236 (ec11169_2319_1_3263 C m) ec11169_2319_1_392 ec11169_2319_1_538 (ec11169_2319_1_3318 C m ec11169_2319_1_127 ec11169_2319_1_338 (nat_lit 4835703278458516694629) (ec11169_2319_1_3309 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667785320)) (ec11169_2319_1_2410 C m))) (ec11169_2319_1_3214 C m (ec11169_2319_1_3228 C m) ec11169_2319_1_479 (nat_lit 2) (ec11169_2319_1_3324 C m ec11169_2319_1_89 (ec11169_2319_1_3228 C m) ec11169_2319_1_849 (ec11169_2319_1_3335 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m) (Nat.add ec11169_2319_1_793 ec11169_2319_1_1411) ec11169_2319_1_236 (ec11169_2319_1_3263 C m) (Nat.mul (nat_lit 4835703278458516694629) ec11169_2319_1_376) (Nat.mul (nat_lit 2) ec11169_2319_1_559) (ec11169_2319_1_3232 C m (nat_lit 4835703278458516694629) (ec11169_2319_1_3306 C m)) (ec11169_2319_1_3291 C m (ec11169_2319_1_3228 C m) ec11169_2319_1_559 (nat_lit 2) (ec11169_2319_1_3320 C m ec11169_2319_1_193 (ec11169_2319_1_3228 C m) (ec11169_2319_1_3210 C m) (ec11169_2319_1_3249 C m)))
    (nat_lit 24) ((by decide +kernel)) (ec11169_2319_1_3281 C m ec11169_2319_1_793 ec11169_2319_1_1411 Bool.true Bool.true (ec11169_2319_1_3322 C m ec11169_2319_1_740 Bool.true (nat_lit 4) (ec11169_2319_1_3277 C m ec11169_2319_1_630 ec11169_2319_1_250 ec11169_2319_1_530 ec11169_2319_1_492 (ec11169_2319_1_3291 C m ec11169_2319_1_615 ec11169_2319_1_460 (nat_lit 10) (ec11169_2319_1_3320 C m ec11169_2319_1_45 ec11169_2319_1_615 ec11169_2319_1_407 (ec11169_2319_1_3299 C m))) (ec11169_2319_1_3232 C m (nat_lit 7) (ec11169_2319_1_3306 C m)) ec11169_2319_1_1906)) (ec11169_2319_1_3281 C m ec11169_2319_1_810 ec11169_2319_1_1077 Bool.true Bool.true (ec11169_2319_1_3322 C m ec11169_2319_1_764 Bool.true (nat_lit 9) (ec11169_2319_1_3277 C m ec11169_2319_1_217 (ec11169_2319_1_3255 C m) ec11169_2319_1_459 ec11169_2319_1_564 (ec11169_2319_1_3291 C m ec11169_2319_1_127 ec11169_2319_1_428 (nat_lit 12089258196146291736576) (ec11169_2319_1_3320 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463640)) (ec11169_2319_1_2622 C m))) (ec11169_2319_1_3229 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_524 (nat_lit 5) (ec11169_2319_1_3317 C m ec11169_2319_1_107 (ec11169_2319_1_3302 C m) ec11169_2319_1_840 (ec11169_2319_1_3256 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m) (Nat.add ec11169_2319_1_634 ec11169_2319_1_694) ec11169_2319_1_217 (ec11169_2319_1_3255 C m)
    (Nat.mul (nat_lit 12089258196146291736576) ec11169_2319_1_279) (Nat.mul (nat_lit 5) ec11169_2319_1_499) (ec11169_2319_1_3233 C m ec11169_2319_1_127 ec11169_2319_1_279 (nat_lit 12089258196146291736576) (ec11169_2319_1_3311 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694632404)) (ec11169_2319_1_3301 C m))) (ec11169_2319_1_3288 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_499 (nat_lit 5) (ec11169_2319_1_3266 C m ec11169_2319_1_114 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3211 C m) (ec11169_2319_1_3260 C m))) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_3217 C m) ec11169_2319_1_634 ec11169_2319_1_694 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2319_1_3217 C m) ec11169_2319_1_230 (ec11169_2319_1_3286 C m) ec11169_2319_1_410 ec11169_2319_1_412 (ec11169_2319_1_3288 C m ec11169_2319_1_127 ec11169_2319_1_302 (nat_lit 1208925819614629173657600) (ec11169_2319_1_3266 C m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694632404)) (ec11169_2319_1_3301 C m))) (ec11169_2319_1_3311 C m ec11169_2319_1_26 (ec11169_2319_1_3286 C m) ec11169_2319_1_430 (ec11169_2319_1_3223 C m)) (ec11169_2319_1_309 (ec11169_2319_1_3227 C m) (ec11169_2319_1_3286 C m) (ec11169_2319_1_309 (ec11169_2319_1_1957 i) (ec11169_2319_1_3227 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT
    (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i) (Nat.add ec11169_2319_1_712 ec11169_2319_1_886) ec11169_2319_1_230 (ec11169_2319_1_1957 i) (Nat.mul (nat_lit 1208925819614629173657600) ec11169_2319_1_266) (ec11169_2319_1_239 ec11169_2319_1_39) (ec11169_2319_1_2217 i (nat_lit 1208925819614629173657600) (ec11169_2319_1_2483 i)) (ec11169_2319_1_2191 i ec11169_2319_1_39 (ec11169_2319_1_1957 i) ec11169_2319_1_382 (ec11169_2319_1_2373 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2319_1_2184 i) ec11169_2319_1_712 ec11169_2319_1_886 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2319_1_2184 i) ec11169_2319_1_672 Bool.true (nat_lit 65535) (ec11169_2319_1_2195 i ec11169_2319_1_248 (ec11169_2319_1_2005 i) ec11169_2319_1_363 ec11169_2319_1_494 (ec11169_2319_1_2197 i ec11169_2319_1_127 ec11169_2319_1_331 (nat_lit 18446744073709551616) (ec11169_2319_1_2191 i (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec11169_2319_1_2442 i))) (ec11169_2319_1_2187 i ec11169_2319_1_71 (ec11169_2319_1_2005 i) (ec11169_2319_1_2031 i) (ec11169_2319_1_2185 i)) (ec11169_2319_1_3366 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))) (ec11169_2319_1_2195 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2319_1_2005 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_1957 i) ec11169_2319_1_255) ec11169_2319_1_517 ec11169_2319_1_640
    (ec11169_2319_1_2197 i (ec11169_2319_1_2005 i) ec11169_2319_1_475 (nat_lit 65536) (ec11169_2319_1_2191 i ec11169_2319_1_71 (ec11169_2319_1_2005 i) (ec11169_2319_1_2031 i) (ec11169_2319_1_2185 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2184 i) (ec11169_2319_1_1957 i) ec11169_2319_1_255 ec11169_2319_1_379 ec11169_2319_1_375 (ec11169_2319_1_2187 i ec11169_2319_1_39 (ec11169_2319_1_1957 i) ec11169_2319_1_382 (ec11169_2319_1_2373 i)) (ec11169_2319_1_2217 i (nat_lit 1048576) (ec11169_2319_1_2483 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_1957 i)).2.1 (ec11169_2319_1_3367 K ec_h0 ec_h1 Q sa C B₀ i genericMarker))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec11169_2319_1_1957 i) (ec11169_2319_1_3227 C m) (ec11169_2319_1_3369 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h))) (ec11169_2319_1_3271 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2319_1_3217 C m) (ec11169_2319_1_3286 C m) (ec11169_2319_1_3240 C m) ec11169_2319_1_370 ec11169_2319_1_513 (ec11169_2319_1_3266 C m ec11169_2319_1_26 (ec11169_2319_1_3286 C m) ec11169_2319_1_430 (ec11169_2319_1_3223 C m)) (ec11169_2319_1_3233 C m (ec11169_2319_1_3302 C m) ec11169_2319_1_502 (nat_lit 500) (ec11169_2319_1_3311 C m ec11169_2319_1_114 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3211 C m) (ec11169_2319_1_3260 C m))) (ec11169_2319_1_3259 C m)))))) (ec11169_2319_1_3322 C m ec11169_2319_1_1026 Bool.true (nat_lit 49) (ec11169_2319_1_3277 C m
    (ec11169_2319_1_3302 C m) (ec11169_2319_1_3310 C m) ec11169_2319_1_534 ec11169_2319_1_803 (ec11169_2319_1_3320 C m ec11169_2319_1_107 (ec11169_2319_1_3302 C m) ec11169_2319_1_840 (ec11169_2319_1_3256 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_2290 C m) (ec11169_2319_1_3228 C m) ec11169_2319_1_644 ec11169_2319_1_548 ec11169_2319_1_519 (ec11169_2319_1_3317 C m ec11169_2319_1_193 (ec11169_2319_1_3228 C m) (ec11169_2319_1_3210 C m) (ec11169_2319_1_3249 C m)) (ec11169_2319_1_3229 C m ec11169_2319_1_615 ec11169_2319_1_484 (nat_lit 1) (ec11169_2319_1_3317 C m ec11169_2319_1_45 ec11169_2319_1_615 ec11169_2319_1_407 (ec11169_2319_1_3299 C m)))) (ec11169_2319_1_3374 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h)))))))) (ec11169_2319_1_3244 C m ec11169_2319_1_368 Bool.true (nat_lit 48357032784585166946275) (ec11169_2319_1_3267 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_2180 C m)) (ec11169_2319_1_3209 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))) (ec11169_2319_1_3360 sa C i m ec11169_2319_1_1583 Bool.false (nat_lit 22517998136852479) (ec11169_2319_1_2515 sa C i m (ec11169_2319_1_2005 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_3273 C m) ec11169_2319_1_638) ec11169_2319_1_958 ec11169_2319_1_1434 (ec11169_2319_1_3357 sa C i m ec11169_2319_1_532 (ec11169_2319_1_2005 i) (ec11169_2319_1_2353 sa C m)
    (ec11169_2319_1_2732 sa C i m)) (ec11169_2319_1_3356 sa C i m (ec11169_2319_1_3273 C m) ec11169_2319_1_638 ec11169_2319_1_1072 ec11169_2319_1_889 (ec11169_2319_1_3364 sa C i m ec11169_2319_1_609 (ec11169_2319_1_3273 C m) (ec11169_2319_1_3354 sa C i m) (ec11169_2319_1_3359 sa C i m)) (ec11169_2319_1_3355 sa C i m (nat_lit 9) (ec11169_2319_1_3362 sa C i m))) (ec11169_2319_1_101 (nat_lit 9) (ec11169_2319_1_1957 i) (ec11169_2319_1_3302 C m) (ec11169_2319_1_3368 K ec_h0 ec_h1 Q sa C B₀ i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m) (Nat.add ec11169_2319_1_1557 ec11169_2319_1_1773) (ec11169_2319_1_1957 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec11169_2319_1_3302 C m)) (ec11169_2319_1_541 ec11169_2319_1_381) (Nat.mul (nat_lit 512) ec11169_2319_1_641) (ec11169_2319_1_3341 C i m ec11169_2319_1_381 (ec11169_2319_1_1957 i) (ec11169_2319_1_3323 C m) (ec11169_2319_1_3337 C i m)) (ec11169_2319_1_3343 C i m (ec11169_2319_1_3302 C m) ec11169_2319_1_641 (nat_lit 512) (ec11169_2319_1_3351 C i m ec11169_2319_1_188 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3250 C m) (ec11169_2319_1_3339 C i m))) (nat_lit 124) ((by decide +kernel)) Bool.true (ec11169_2319_1_3350 C i m ec11169_2319_1_1557 ec11169_2319_1_1773 Bool.true Bool.true (ec11169_2319_1_3350 C i m ec11169_2319_1_1147 ec11169_2319_1_1290 Bool.true Bool.true (ec11169_2319_1_3344 C i m ec11169_2319_1_1085 Bool.true
    (nat_lit 124) (ec11169_2319_1_3345 C i m (ec11169_2319_1_1957 i) (ec11169_2319_1_3227 C m) ec11169_2319_1_701 ec11169_2319_1_675 (ec11169_2319_1_3351 C i m ec11169_2319_1_381 (ec11169_2319_1_1957 i) (ec11169_2319_1_3323 C m) (ec11169_2319_1_3337 C i m)) (ec11169_2319_1_3346 C i m) (ec11169_2319_1_3369 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h))) (ec11169_2319_1_3350 C i m ec11169_2319_1_622 ec11169_2319_1_1038 Bool.true Bool.false (ec11169_2319_1_3344 C i m ec11169_2319_1_594 Bool.true (nat_lit 3626777458843887520972799) (ec11169_2319_1_3345 C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2319_1_127 (nat_lit 0) ec11169_2319_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2319_1_3342 C i m)) (ec11169_2319_1_3338 C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec11169_2319_1_3344 C i m ec11169_2319_1_990 Bool.false (nat_lit 127) (ec11169_2319_1_3353 C i m (ec11169_2319_1_3227 C m) (ec11169_2319_1_3286 C m) ec11169_2319_1_677 ec11169_2319_1_600 (ec11169_2319_1_3351 C i m ec11169_2319_1_312 (ec11169_2319_1_3227 C m) (ec11169_2319_1_2355 C m) (ec11169_2319_1_2691 C i m)) (ec11169_2319_1_3341 C i m ec11169_2319_1_78 (ec11169_2319_1_3286 C m) (ec11169_2319_1_3278 C m) (ec11169_2319_1_3340 C i m)) (ec11169_2319_1_3294 C m))))) (ec11169_2319_1_3350 C i m ec11169_2319_1_1510 ec11169_2319_1_1474 Bool.true Bool.true (ec11169_2319_1_3350 C i m ec11169_2319_1_1037 ec11169_2319_1_1266 Bool.false Bool.true (ec11169_2319_1_3344 C i m ec11169_2319_1_968 Bool.false
    (nat_lit 127) (ec11169_2319_1_3353 C i m (ec11169_2319_1_3286 C m) (ec11169_2319_1_3240 C m) ec11169_2319_1_607 ec11169_2319_1_665 (ec11169_2319_1_3351 C i m ec11169_2319_1_78 (ec11169_2319_1_3286 C m) (ec11169_2319_1_3278 C m) (ec11169_2319_1_3340 C i m)) (ec11169_2319_1_3352 C i m (ec11169_2319_1_3302 C m) ec11169_2319_1_624 (nat_lit 500) (ec11169_2319_1_3341 C i m ec11169_2319_1_188 (ec11169_2319_1_3302 C m) (ec11169_2319_1_3250 C m) (ec11169_2319_1_3339 C i m))) (ec11169_2319_1_3259 C m))) (ec11169_2319_1_3344 C i m ec11169_2319_1_1245 Bool.true (nat_lit 2) (ec11169_2319_1_3345 C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2319_1_3218 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_3227 C m) ec11169_2319_1_255) ec11169_2319_1_608 ec11169_2319_1_948 (ec11169_2319_1_3343 C i m (ec11169_2319_1_3218 C m) ec11169_2319_1_586 (nat_lit 65536) (ec11169_2319_1_3351 C i m ec11169_2319_1_49 (ec11169_2319_1_3218 C m) ec11169_2319_1_437 (ec11169_2319_1_3336 C i m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2319_1_3342 C i m) (ec11169_2319_1_3227 C m) ec11169_2319_1_255 ec11169_2319_1_675 ec11169_2319_1_579 (ec11169_2319_1_3346 C i m) (ec11169_2319_1_3352 C i m ec11169_2319_1_127 ec11169_2319_1_563 (nat_lit 1048576) (ec11169_2319_1_3338 C i m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2319_1_3227 C m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec11169_2319_1_3227 C m) (ec11169_2319_1_3372 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h)))))) (ec11169_2319_1_3350 C i m ec11169_2319_1_1078 ec11169_2319_1_1080 Bool.true Bool.true (ec11169_2319_1_3344 C i m ec11169_2319_1_1023 Bool.true (nat_lit 196607) (ec11169_2319_1_3345 C i m (ec11169_2319_1_2005 i) (ec11169_2319_1_3218 C m) ec11169_2319_1_741 ec11169_2319_1_575 (ec11169_2319_1_3351 C i m ec11169_2319_1_466 (ec11169_2319_1_2005 i) (ec11169_2319_1_3347 C i m) (ec11169_2319_1_3349 C i m)) (ec11169_2319_1_3341 C i m ec11169_2319_1_49 (ec11169_2319_1_3218 C m) ec11169_2319_1_437 (ec11169_2319_1_3336 C i m)) (ec11169_2319_1_3371 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m h))) (ec11169_2319_1_3344 C i m ec11169_2319_1_1031 Bool.true (nat_lit 196607) (ec11169_2319_1_3345 C i m ec11169_2319_1_248 (ec11169_2319_1_2005 i) ec11169_2319_1_588 ec11169_2319_1_738 (ec11169_2319_1_3343 C i m ec11169_2319_1_127 ec11169_2319_1_557 (nat_lit 18446744073709551616) (ec11169_2319_1_3351 C i m (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507109835375550098304500)) (ec11169_2319_1_2713 C i m))) (ec11169_2319_1_3341 C i m ec11169_2319_1_466 (ec11169_2319_1_2005 i) (ec11169_2319_1_3347 C i m) (ec11169_2319_1_3349 C i m)) (ec11169_2319_1_3366 K ec_h0 ec_h1 Q sa C B₀ i genericMarker)))))))))))))) ((by decide +kernel))

private theorem ec11169_2319_1_3376 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (ec11169_2319_1_3375 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3377 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))) → And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))) (ec11169_2319_1_3376 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3409 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.add k l) (Bool.or s t) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2561 sa C B₀ i m

private theorem ec11169_2319_1_3410 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2549 sa C B₀ i m) (Nat.mul (Nat.succ n) k) s :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2552 sa C B₀ i m

private theorem ec11169_2319_1_3411 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m))) ↦ ec11169_2319_1_979 (ec11169_2319_1_2545 sa C B₀ i m) ec11169_2319_1_1930 (ec11169_2319_1_3409 sa C B₀ i m ec11169_2319_1_1919 ec11169_2319_1_1925 Bool.true Bool.true (ec11169_2319_1_3409 sa C B₀ i m ec11169_2319_1_1882 ec11169_2319_1_1897 Bool.true Bool.true (ec11169_2319_1_3014 sa C B₀ i m (ec11169_2319_1_2909 sa C B₀ i m (ec11169_2319_1_3409 sa C B₀ i m ec11169_2319_1_1723 ec11169_2319_1_1713 Bool.false Bool.false (ec11169_2319_1_3410 sa C B₀ i m ec11169_2319_1_1719 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2556 sa C B₀ i m (ec11169_2319_1_3408 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_1423 ec11169_2319_1_1415 (ec11169_2319_1_2546 sa C B₀ i m ec11169_2319_1_925 (ec11169_2319_1_3408 sa i) (ec11169_2319_1_2534 sa C B₀ i m) (ec11169_2319_1_2551 sa C B₀ i m)) (ec11169_2319_1_2550 sa C B₀ i m ec11169_2319_1_902 (ec11169_2319_1_2004 m) (ec11169_2319_1_2525 sa C B₀ i m) (ec11169_2319_1_2694 sa C B₀ i m)) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_3410 sa C B₀ i m ec11169_2319_1_1709 Bool.false (nat_lit 1048575) (ec11169_2319_1_3004 sa C B₀ i m (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe B₀ (ec11169_2319_1_2010 C m) h).2))))) (ec11169_2319_1_3178 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)) (ec11169_2319_1_3204 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)) ((by decide +kernel))

private theorem ec11169_2319_1_3412 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m)) (ec11169_2319_1_3411 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3413 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))))) → And (ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))))) (ec11169_2319_1_3412 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3415 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2575 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3416 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2319_1_2572 K ec_h0 ec_h1 Q sa C i m) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2579 K ec_h0 ec_h1 Q sa C i m

private theorem ec11169_2319_1_3417 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → Not (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) (h : Not (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m))) ↦ ec11169_2319_1_979 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m) ec11169_2319_1_1930 (ec11169_2319_1_3416 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1919 ec11169_2319_1_1925 Bool.true Bool.true (ec11169_2319_1_3416 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1882 ec11169_2319_1_1897 Bool.true Bool.true (ec11169_2319_1_3037 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_2929 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3416 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1723 ec11169_2319_1_1713 Bool.false Bool.false (ec11169_2319_1_3415 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1719 Bool.false (nat_lit 343597383679) (ec11169_2319_1_2574 K ec_h0 ec_h1 Q sa C i m (ec11169_2319_1_3414 sa i) (ec11169_2319_1_2004 m) ec11169_2319_1_1423 ec11169_2319_1_1415 (ec11169_2319_1_2569 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_925 (ec11169_2319_1_3414 sa i) (ec11169_2319_1_2540 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2567 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2568 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_902 (ec11169_2319_1_2004 m) (ec11169_2319_1_2532 K ec_h0 ec_h1 Q sa C i m) (ec11169_2319_1_2695 K ec_h0 ec_h1 Q sa C i m)) (ec11169_2319_1_2278 sa i m a))) (ec11169_2319_1_3415 K ec_h0 ec_h1 Q sa C i m ec11169_2319_1_1709 Bool.false (nat_lit 1048575) (ec11169_2319_1_3022 K ec_h0 ec_h1 Q sa C i m (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m) h).2))))) (ec11169_2319_1_3179 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m)) (ec11169_2319_1_3205 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)) ((by decide +kernel))

private theorem ec11169_2319_1_3418 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @Classical.byContradiction (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (ec11169_2319_1_3417 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3419 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))) → And (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ @And.intro (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))))) (ec11169_2319_1_3418 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3483 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3377 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3482_q846 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3484 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3419 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3483 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

private theorem ec11169_2319_1_3485 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i → ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_1 B₀ (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_1967 K ec_h0 ec_h1 Q) (ec11169_2319_1_2010 C m)) (And (ec11169_2319_1_1 (ec11169_2319_1_2047 C m) i) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1956 C m) (ec11169_2319_1_2053 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1962 C m) (ec11169_2319_1_2033 C m)) (And (ec11169_2319_1_17 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2033 C m)) (ec11169_2319_1_17 (ec11169_2319_1_2054 C m) (ec11169_2319_1_1972 K ec_h0 ec_h1 Q)))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec11169_2319_1_35 (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) i) (m : Nat) (a : @Eq Nat m (ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa))) ↦ ec11169_2319_1_3413 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a (ec11169_2319_1_3484 K ec_h0 ec_h1 Q sa C B₀ i genericMarker m a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma slack_ok_q846_oai (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  exact (by rename_i ec_h0 ec_h1; exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec11169_2319_1_35 (fun (b : Nat) ↦ ∀ (m : Nat), @Eq Nat m (ec11169_2319_1_455 b (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)) → And (ec11169_2319_1_1 B₀ (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C)))) (And (ec11169_2319_1_1 (ec11169_2319_1_105 K ec_h0 ec_h1 Q) (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C)))) (And (ec11169_2319_1_1 (ec11169_2319_1_455 (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C))) ec11169_2319_1_94) b) (And (ec11169_2319_1_17 (ec11169_2319_1_37 m) (Real.exp (ec11169_2319_1_37 (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C)))))) (And (ec11169_2319_1_17 (ec11169_2319_1_453 (ec11169_2319_1_37 m) C) (Real.exp (ec11169_2319_1_37 (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C)))))) (And (ec11169_2319_1_17 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) C) (ec11169_2319_1_37 (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C))))) (And (ec11169_2319_1_17 (ec11169_2319_1_73 K ec_h0 ec_h1 Q) (ec11169_2319_1_37 (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C))))) (ec11169_2319_1_17 (ec11169_2319_1_521 (ec11169_2319_1_37 (ec11169_2319_1_328 (ec11169_2319_1_453 (Real.log (ec11169_2319_1_37 m)) (ec11169_2319_1_501 C))))) (ec11169_2319_1_86 K ec_h0 ec_h1 Q))))))))) (ec11169_2319_1_1888 K ec_h0 ec_h1 Q sa C B₀) (ec11169_2319_1_3485 K ec_h0 ec_h1 Q sa C B₀)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846_oai
