-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23422_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:47:25.82652+00:00
-- url     : https://prove2.me/submissions/5ff77165-00a7-436b-a707-e432a1579b3d

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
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

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_441 :
    ∀ (x : @Subtype Nat ec53842_1252_1_0), ec53842_1252_1_0 (@Subtype.val Nat ec53842_1252_1_0 x) :=
  @Subtype.prop Nat ec53842_1252_1_0

private theorem ec53842_1252_1_599 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_1252_1_513 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_1252_1_513

private theorem ec53842_1252_1_653 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s ec53842_1252_1_519 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_742 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_776 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_845 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_519 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_850 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

private theorem ec53842_1252_1_2798 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 → @LE.le Real Real.instLE ec53842_1252_1_2622 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_4493 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4353 c) → @LE.le Real Real.instLE x (ec53842_1252_1_4353 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4505 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_4353 c) (ec53842_1252_1_4353 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4527 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4537 :
    ∀ (c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_4353 c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_4353 c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_4353 c)) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_4353 c) (nat_lit 1048576)

private theorem ec53842_1252_1_4630 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) x :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4635 :
    ∀ (c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4680 :
    ∀ (c : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ ec53842_1252_1_4527 c (nat_lit 2)

private theorem ec53842_1252_1_4683 :
    ∀ (c : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 1) x → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) x :=
  fun (c : Nat) ↦ ec53842_1252_1_4630 c (nat_lit 1)

private theorem ec53842_1252_1_4690 :
    ∀ (c : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ ec53842_1252_1_4527 c (nat_lit 1)

private theorem ec53842_1252_1_4703 :
    ∀ (c : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 2) x → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) x :=
  fun (c : Nat) ↦ ec53842_1252_1_4630 c (nat_lit 2)

private theorem ec53842_1252_1_4869 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  ec53842_1252_1_742 ec53842_1252_1_4322

private theorem ec53842_1252_1_4879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_519 ec53842_1252_1_4322 :=
  ec53842_1252_1_653 ec53842_1252_1_4322

private theorem ec53842_1252_1_4883 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  ec53842_1252_1_776 ec53842_1252_1_4322

private theorem ec53842_1252_1_4943 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_4945 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_6153 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) ec53842_1252_1_378 (ec53842_1252_1_5683 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_5683 c)

private theorem ec53842_1252_1_6159 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_5683 c)

private theorem ec53842_1252_1_6162 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_5683 c)

private theorem ec53842_1252_1_8214 :
    ∀ (c i : Nat), ec53842_1252_1_5131 c i → ec53842_1252_1_5131 c i :=
  fun (c : Nat) ↦ @ec53842_1252_1_429 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c)

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_9742 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_5683 c) ec53842_1252_1_85 (ec53842_1252_1_4353 c) ec53842_1252_1_1697 (ec53842_1252_1_6153 c)

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_11554 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 :=
  ec53842_1252_1_845 ec53842_1252_1_4322 ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_4884) ec53842_1252_1_8685 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_4945 ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false ec53842_1252_1_10920 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_3890))

private theorem ec53842_1252_1_11628 :
    ∀ (c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) (ec53842_1252_1_794 (ec53842_1252_1_5683 c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_6155 c)) (ec53842_1252_1_6159 c ec53842_1252_1_85 (ec53842_1252_1_4353 c) ec53842_1252_1_1697 (ec53842_1252_1_6153 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_6155 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_6155 c)) (ec53842_1252_1_6162 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9742 c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_965 (ec53842_1252_1_4353 c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6159 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9742 c))) (ec53842_1252_1_6162 c ec53842_1252_1_85 (ec53842_1252_1_4353 c) ec53842_1252_1_1697 (ec53842_1252_1_6153 c)) (ec53842_1252_1_4537 c ec53842_1252_1_576 (ec53842_1252_1_4493 c ec53842_1252_1_960 (ec53842_1252_1_3583 c) (ec53842_1252_1_4505 c))).1)))

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11799 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11824 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11799 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11940 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11824 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12380 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k)

private theorem ec53842_1252_1_12538 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12169 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_12169 k)).2.1

private theorem ec53842_1252_1_12986 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_4688 c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_4688 c (ec53842_1252_1_239 k)) (ec53842_1252_1_8214 c k (ec53842_1252_1_11940 ι ec_h0 C c S k genericMarker).2)

private theorem ec53842_1252_1_12999 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11886 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11886 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11886 s)).2.1 (ec53842_1252_1_11738 s ec53842_1252_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 12500))).1

private theorem ec53842_1252_1_13259 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4680 c (ec53842_1252_1_239 k) (ec53842_1252_1_12986 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13590 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4690 c (ec53842_1252_1_11895 k) (ec53842_1252_1_13259 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14213 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4635 c (ec53842_1252_1_12169 k) (ec53842_1252_1_11628 c) (ec53842_1252_1_4683 c (ec53842_1252_1_12169 k) (ec53842_1252_1_13590 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14269 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_4635 c (ec53842_1252_1_11895 k) (ec53842_1252_1_11628 c) (ec53842_1252_1_4703 c (ec53842_1252_1_11895 k) (ec53842_1252_1_13259 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_14631 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12538 k (ec53842_1252_1_12380 k (ec53842_1252_1_14213 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19970 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_599 (ec53842_1252_1_533 p) (@Nat.Prime.two_le (ec53842_1252_1_533 p) (ec53842_1252_1_441 p))

private theorem ec53842_1252_1_20004 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14269 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20186 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19737 p) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_2798 (ec53842_1252_1_19737 p) ec53842_1252_1_11554 (ec53842_1252_1_19970 p)

private theorem ec53842_1252_1_20419 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_1252_1_19737 p) (ec53842_1252_1_239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_1252_1_533 p) s hp) (ec53842_1252_1_20186 p)

private theorem ec53842_1252_1_21182 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5119 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21184 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21186 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21187 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

private theorem ec53842_1252_1_21189 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21190 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21191 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21192 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21193 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21195 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21199 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21183 c k s p B)

private theorem ec53842_1252_1_21447 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_5008 (ec53842_1252_1_21149 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_5008 (ec53842_1252_1_19754 B) (ec53842_1252_1_21149 c k s p B) (ec53842_1252_1_21184 c k s p B)

private theorem ec53842_1252_1_21495 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4809 (ec53842_1252_1_21104 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4809 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21104 c k s p) (ec53842_1252_1_21447 c k s p B)

private theorem ec53842_1252_1_21537 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4649 (ec53842_1252_1_21071 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4649 (ec53842_1252_1_12215 s) (ec53842_1252_1_21071 c k s p) (ec53842_1252_1_21495 c k s p B)

private theorem ec53842_1252_1_21573 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4483 (ec53842_1252_1_21019 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4483 (ec53842_1252_1_12098 s) (ec53842_1252_1_21019 c k s p) (ec53842_1252_1_21537 c k s p B)

private theorem ec53842_1252_1_21598 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4200 (ec53842_1252_1_20981 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4200 (ec53842_1252_1_11886 s) (ec53842_1252_1_20981 c k s p) (ec53842_1252_1_21573 c k s p B)

private theorem ec53842_1252_1_21632 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_4012 (ec53842_1252_1_20973 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_4012 (ec53842_1252_1_12320 s) (ec53842_1252_1_20973 c k s p) (ec53842_1252_1_21598 c k s p B)

private theorem ec53842_1252_1_21661 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119 ec53842_1252_1_3807) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21186 c k s p B ec53842_1252_1_3807 (ec53842_1252_1_11878 s) (ec53842_1252_1_20942 c k s p) (ec53842_1252_1_21632 c k s p B)

private theorem ec53842_1252_1_21662 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3807 (ec53842_1252_1_20942 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3807 (ec53842_1252_1_11878 s) (ec53842_1252_1_20942 c k s p) (ec53842_1252_1_21632 c k s p B)

private theorem ec53842_1252_1_21697 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3735 (ec53842_1252_1_20897 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3735 (ec53842_1252_1_19943 p) (ec53842_1252_1_20897 c k s p) (ec53842_1252_1_21662 c k s p B)

private theorem ec53842_1252_1_21723 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3408 (ec53842_1252_1_20880 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3408 (ec53842_1252_1_12414 k) (ec53842_1252_1_20880 c k s p) (ec53842_1252_1_21697 c k s p B)

private theorem ec53842_1252_1_21739 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3295 (ec53842_1252_1_20809 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3295 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20809 c k s p) (ec53842_1252_1_21723 c k s p B)

private theorem ec53842_1252_1_21762 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_3006 (ec53842_1252_1_20782 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_3006 (ec53842_1252_1_12169 k) (ec53842_1252_1_20782 c k s p) (ec53842_1252_1_21739 c k s p B)

private theorem ec53842_1252_1_21777 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2775 (ec53842_1252_1_20693 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2775 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20693 c k s p) (ec53842_1252_1_21762 c k s p B)

private theorem ec53842_1252_1_21794 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2664 (ec53842_1252_1_20674 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2664 (ec53842_1252_1_11895 k) (ec53842_1252_1_20674 c s p) (ec53842_1252_1_21777 c k s p B)

private theorem ec53842_1252_1_21812 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2505 (ec53842_1252_1_20628 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2505 (ec53842_1252_1_19857 p) (ec53842_1252_1_20628 c s p) (ec53842_1252_1_21794 c k s p B)

private theorem ec53842_1252_1_21827 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_2162 (ec53842_1252_1_20602 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_2162 (ec53842_1252_1_4353 c) (ec53842_1252_1_20602 c s p) (ec53842_1252_1_21812 c k s p B)

private theorem ec53842_1252_1_21841 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_1997 (ec53842_1252_1_20581 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_1997 (ec53842_1252_1_614 c) (ec53842_1252_1_20581 c s p) (ec53842_1252_1_21827 c k s p B)

private theorem ec53842_1252_1_21854 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_1723 (ec53842_1252_1_20402 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_1723 (ec53842_1252_1_20174 s p) (ec53842_1252_1_20402 c s p) (ec53842_1252_1_21841 c k s p B)

private theorem ec53842_1252_1_21867 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_1210 (ec53842_1252_1_20328 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_1210 (ec53842_1252_1_344 c) (ec53842_1252_1_20328 c s p) (ec53842_1252_1_21854 c k s p B)

private theorem ec53842_1252_1_21881 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_712 ec53842_1252_1_5606 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_712 (ec53842_1252_1_20223 c s p) ec53842_1252_1_5606 (ec53842_1252_1_21867 c k s p B)

private theorem ec53842_1252_1_21894 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_393 ec53842_1252_1_3112 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_393 ec53842_1252_1_2813 ec53842_1252_1_3112 (ec53842_1252_1_21881 c k s p B)

private theorem ec53842_1252_1_21906 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B) ec53842_1252_1_134 ec53842_1252_1_1365 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21187 c k s p B ec53842_1252_1_134 ec53842_1252_1_984 ec53842_1252_1_1365 (ec53842_1252_1_21894 c k s p B)

private theorem ec53842_1252_1_21917 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21186 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 142750238123025875016552055780012)) (ec53842_1252_1_21906 c k s p B)

private theorem ec53842_1252_1_21925 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21183 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5299) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21190 c k s p B ec53842_1252_1_576 ec53842_1252_1_5299 (nat_lit 1048576) (ec53842_1252_1_21917 c k s p B)

private theorem ec53842_1252_1_22215 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12608 k) (ec53842_1252_1_12417 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_7003 ec53842_1252_1_8761) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21192 c k s p B (ec53842_1252_1_12608 k) (ec53842_1252_1_12417 k) ec53842_1252_1_7003 ec53842_1252_1_8761 (ec53842_1252_1_21189 c k s p B (ec53842_1252_1_12414 k) ec53842_1252_1_6916 (nat_lit 65536) (ec53842_1252_1_21182 c k s p B ec53842_1252_1_3408 (ec53842_1252_1_12414 k) (ec53842_1252_1_20880 c k s p) (ec53842_1252_1_21697 c k s p B))) (ec53842_1252_1_21193 c k s p B (ec53842_1252_1_12169 k) ec53842_1252_1_965 ec53842_1252_1_6662 ec53842_1252_1_5347 (ec53842_1252_1_21186 c k s p B ec53842_1252_1_3006 (ec53842_1252_1_12169 k) (ec53842_1252_1_20782 c k s p) (ec53842_1252_1_21739 c k s p B)) (ec53842_1252_1_21925 c k s p B))

private theorem ec53842_1252_1_22217 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_7003 ec53842_1252_1_8761) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22215 c k s p B (ec53842_1252_1_14631 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22239 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ (nat_lit 1310719)) ec53842_1252_1_10064) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21191 c k s p B ec53842_1252_1_10064 Bool.true (nat_lit 1310719) (ec53842_1252_1_22217 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22327 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_6808 ec53842_1252_1_8645) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21192 c k s p B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_6808 ec53842_1252_1_8645 (ec53842_1252_1_21189 c k s p B (ec53842_1252_1_12169 k) ec53842_1252_1_6728 (nat_lit 65536) (ec53842_1252_1_21182 c k s p B ec53842_1252_1_3006 (ec53842_1252_1_12169 k) (ec53842_1252_1_20782 c k s p) (ec53842_1252_1_21739 c k s p B))) (ec53842_1252_1_21193 c k s p B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_6498 ec53842_1252_1_5347 (ec53842_1252_1_21186 c k s p B ec53842_1252_1_2664 (ec53842_1252_1_11895 k) (ec53842_1252_1_20674 c s p) (ec53842_1252_1_21777 c k s p B)) (ec53842_1252_1_21925 c k s p B))

private theorem ec53842_1252_1_22329 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_6808 ec53842_1252_1_8645) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22327 c k s p B (ec53842_1252_1_20004 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22349 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ (nat_lit 19)) ec53842_1252_1_9970) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21191 c k s p B ec53842_1252_1_9970 Bool.true (nat_lit 19) (ec53842_1252_1_22329 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22365 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) ec53842_1252_1_10101 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_10006 ec53842_1252_1_10101) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21199 c k s p B ec53842_1252_1_10006 ec53842_1252_1_10101 Bool.true Bool.true (ec53842_1252_1_22349 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_22549 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_614 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_344 c) ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_6248 ec53842_1252_1_8365) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21192 c k s p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_614 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_344 c) ec53842_1252_1_965) ec53842_1252_1_6248 ec53842_1252_1_8365 (ec53842_1252_1_21189 c k s p B (ec53842_1252_1_614 c) ec53842_1252_1_6057 (nat_lit 65536) (ec53842_1252_1_21182 c k s p B ec53842_1252_1_1997 (ec53842_1252_1_614 c) (ec53842_1252_1_20581 c s p) (ec53842_1252_1_21827 c k s p B))) (ec53842_1252_1_21193 c k s p B (ec53842_1252_1_344 c) ec53842_1252_1_965 ec53842_1252_1_5808 ec53842_1252_1_5347 (ec53842_1252_1_21186 c k s p B ec53842_1252_1_1210 (ec53842_1252_1_344 c) (ec53842_1252_1_20328 c s p) (ec53842_1252_1_21854 c k s p B)) (ec53842_1252_1_21925 c k s p B))

private theorem ec53842_1252_1_22551 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_6248 ec53842_1252_1_8365) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22549 c k s p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_344 c)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules c).1)

private theorem ec53842_1252_1_22567 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.mul (Nat.succ (nat_lit 90071992547409919)) ec53842_1252_1_9676) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21191 c k s p B ec53842_1252_1_9676 Bool.true (nat_lit 90071992547409919) (ec53842_1252_1_22551 c k s p B)

private theorem ec53842_1252_1_23070 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_10340 ec53842_1252_1_9740) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21199 c k s p B ec53842_1252_1_10340 ec53842_1252_1_9740 Bool.true Bool.true (ec53842_1252_1_21191 c k s p B ec53842_1252_1_10315 Bool.true (nat_lit 5902958103587056517119) (ec53842_1252_1_21192 c k s p B (ec53842_1252_1_12453 s) (ec53842_1252_1_12159 s) ec53842_1252_1_7688 ec53842_1252_1_9036 (ec53842_1252_1_21189 c k s p B (ec53842_1252_1_12215 s) ec53842_1252_1_7590 (nat_lit 65536) (ec53842_1252_1_21182 c k s p B ec53842_1252_1_4649 (ec53842_1252_1_12215 s) (ec53842_1252_1_21071 c k s p) (ec53842_1252_1_21495 c k s p B))) (ec53842_1252_1_21193 c k s p B (ec53842_1252_1_11886 s) ec53842_1252_1_965 ec53842_1252_1_7382 ec53842_1252_1_5347 (ec53842_1252_1_21186 c k s p B ec53842_1252_1_4200 (ec53842_1252_1_11886 s) (ec53842_1252_1_20981 c k s p) (ec53842_1252_1_21573 c k s p B)) (ec53842_1252_1_21925 c k s p B)) (ec53842_1252_1_12999 s))) (ec53842_1252_1_22567 c k s p B)

private theorem ec53842_1252_1_23114 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_10006 ec53842_1252_1_10101) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22365 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_22239 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23185 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_9268 ec53842_1252_1_11111) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21199 c k s p B ec53842_1252_1_9268 ec53842_1252_1_11111 Bool.false Bool.true (ec53842_1252_1_21191 c k s p B ec53842_1252_1_9194 Bool.false (nat_lit 5902958103587056517119) (ec53842_1252_1_21195 c k s p B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_5464 ec53842_1252_1_7721 (ec53842_1252_1_21182 c k s p B ec53842_1252_1_134 ec53842_1252_1_984 ec53842_1252_1_1365 (ec53842_1252_1_21894 c k s p B)) (ec53842_1252_1_21186 c k s p B ec53842_1252_1_5008 (ec53842_1252_1_19754 B) (ec53842_1252_1_21149 c k s p B) (ec53842_1252_1_21184 c k s p B)) (ec53842_1252_1_19766 B hB))) (ec53842_1252_1_23070 c k s p B)

private theorem ec53842_1252_1_23190 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) ec53842_1252_1_11295 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_11300 ec53842_1252_1_11295) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21199 c k s p B ec53842_1252_1_11300 ec53842_1252_1_11295 Bool.true Bool.true (ec53842_1252_1_23185 c k s p B hB)

private theorem ec53842_1252_1_23214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_9310 ec53842_1252_1_11102) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) ↦ ec53842_1252_1_21199 c k s p B ec53842_1252_1_9310 ec53842_1252_1_11102 Bool.false Bool.true (ec53842_1252_1_21191 c k s p B ec53842_1252_1_9223 Bool.false (nat_lit 9671288497754961656519065599979) (ec53842_1252_1_21195 c k s p B (ec53842_1252_1_19857 p) (ec53842_1252_1_11878 s) ec53842_1252_1_6338 ec53842_1252_1_7181 (ec53842_1252_1_21182 c k s p B ec53842_1252_1_2505 (ec53842_1252_1_19857 p) (ec53842_1252_1_20628 c s p) (ec53842_1252_1_21794 c k s p B)) (ec53842_1252_1_21661 c k s p B) (ec53842_1252_1_20419 s p hp))) (ec53842_1252_1_23114 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23420 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_11300 ec53842_1252_1_11295) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23190 c k s p B hB (ec53842_1252_1_23214 ι ec_h0 C c S k genericMarker s p hp B)

private theorem ec53842_1252_1_23422_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) ec53842_1252_1_11568 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21183 c k s p B) (Nat.add ec53842_1252_1_11543 ec53842_1252_1_11568) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21199 c k s p B ec53842_1252_1_11543 ec53842_1252_1_11568 Bool.true Bool.true (ec53842_1252_1_23420 ι ec_h0 C c S k genericMarker s p hp B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23422_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23422_s841_oai
