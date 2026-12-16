-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.realization_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:41:53.112035+00:00
-- url     : https://prove2.me/submissions/9be45c17-d79a-4b38-9b18-7e2230efafe9

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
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
import Definitions.hex_cb.hex_b7.Def_OAIQ846ER020
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_51.hex_39.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_width_le_Q_q846
import Theorems.hex_2f.hex_b1.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Realization_width_with_charge_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Expr
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operator formulas

For the ERH high-digit upgrade, one must evaluate certain polarized slope-window
coefficients by *small computations*. These coefficients act on a vector indexed by a
finite type of angular cells. The elementary operations are integer linear combinations,
selection of component blocks, and application of a "letter" matrix.

This file defines formulas corresponding to computations, with a direct interpretation
as matrices over a ring (e.g. endomorphisms of an additive group). The data beyond the
matrix itself are important; in application the operations have to be performed over
algebraic integers, using fan splits that need not be linear. A formula is a tree, rather
than a DAG; the constructions will tolerate the cost of duplicating intermediate
computations, provided they are suitably balanced.

## Notation

* `Expr C L`: formulas for cells `C` and letter alphabet `L`.
* `Expr.eval T f`: matrix interpretation of `f` when the letters are matrices `T`.
* `Expr.mass`, `Expr.deg`, `Expr.leaves`: costs for widths and split counts.
* `Expr.Forces`: witness that every contributing path contains a block with a property.
* `Expr.Homogeneous`: witness of homogeneous weighted degree, with scaling lemma.

Comparison with paper ERH § "Evaluating windows on vectors":
here paths go from root **operation** to inputs when viewing an expression recursively,
but from input to output in the actual vector computation. More precisely, the paths
for tracking costs follow one branch at sums and **both** factors (right first) at
products. A leaf `block` applies just one matrix block (equivalently, restrict input
cell, apply letter, restrict output cell).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Expr

variable {C L : Type}

theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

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

/-- Shorthand to pass all bounds to `scl`. -/
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩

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

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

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
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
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

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

private theorem ec53995_1246_1_46 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_1246_1_44 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1246_1_44 p))) (ec53995_1246_1_44 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1246_1_44 p)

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

private theorem ec53995_1246_1_151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1246_1_142 p)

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

private theorem ec53995_1246_1_164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_20 (ec53995_1246_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)

private theorem ec53995_1246_1_165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_9 (ec53995_1246_1_48 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_9 (ec53995_1246_1_50 p) (ec53995_1246_1_48 p) (ec53995_1246_1_164 p)

private theorem ec53995_1246_1_166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_2 (ec53995_1246_1_35 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_2 ec53995_1246_1_17 (ec53995_1246_1_35 p) (ec53995_1246_1_165 p)

private theorem ec53995_1246_1_167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) ec53995_1246_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_52 ec53995_1246_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_144 p ec53995_1246_1_2 ec53995_1246_1_17 (ec53995_1246_1_35 p) (ec53995_1246_1_165 p)

private theorem ec53995_1246_1_168 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (ec53995_1246_1_24 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_52 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_144 p (nat_lit 1) (ec53995_1246_1_24 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 170080551252)) (ec53995_1246_1_166 p)

private theorem ec53995_1246_1_169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1246_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) ec53995_1246_1_7 ec53995_1246_1_112 ec53995_1246_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1246_1_142 p) ec53995_1246_1_16 ec53995_1246_1_5 ec53995_1246_1_83 ec53995_1246_1_85 (ec53995_1246_1_146 p ec53995_1246_1_6 ec53995_1246_1_81 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p))) (ec53995_1246_1_140 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p))) (ec53995_1246_1_144 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p))

private theorem ec53995_1246_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_169 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_1246_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_70 ec53995_1246_1_74) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_148 p ec53995_1246_1_31 (ec53995_1246_1_23 p) ec53995_1246_1_70 ec53995_1246_1_74 (ec53995_1246_1_140 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)) (ec53995_1246_1_144 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1246_1_26 (ec53995_1246_1_13 p) (ec53995_1246_1_32 p) ec53995_1246_1_154)

private theorem ec53995_1246_1_172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_1246_1_23 p) (ec53995_1246_1_24 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_73 ec53995_1246_1_55) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_148 p (ec53995_1246_1_23 p) (ec53995_1246_1_24 p) ec53995_1246_1_73 ec53995_1246_1_55 (ec53995_1246_1_140 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)) (ec53995_1246_1_168 p)

private theorem ec53995_1246_1_173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_1246_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_1246_1_42) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_61 ec53995_1246_1_79) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_151 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_1246_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_1246_1_42) ec53995_1246_1_61 ec53995_1246_1_79 (ec53995_1246_1_146 p ec53995_1246_1_17 ec53995_1246_1_57 (nat_lit 69) (ec53995_1246_1_140 p ec53995_1246_1_2 ec53995_1246_1_17 (ec53995_1246_1_35 p) (ec53995_1246_1_165 p))) (ec53995_1246_1_150 p ec53995_1246_1_42 ec53995_1246_1_75 (nat_lit 100) (ec53995_1246_1_144 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)))

private theorem ec53995_1246_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_61 ec53995_1246_1_79) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_173 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_1246_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_99 Bool.false (nat_lit 838860543) (ec53995_1246_1_171 p)

private theorem ec53995_1246_1_176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_124) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_124 Bool.false (nat_lit 838860543) (ec53995_1246_1_170 p)

private theorem ec53995_1246_1_177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 167116748)) ec53995_1246_1_100) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_100 Bool.true (nat_lit 167116748) (ec53995_1246_1_174 p)

private theorem ec53995_1246_1_178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_125 ec53995_1246_1_131) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_125 ec53995_1246_1_131 Bool.false Bool.false (ec53995_1246_1_176 p)

private theorem ec53995_1246_1_179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_73 ec53995_1246_1_55) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_172 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_1246_1_13 p) (ec53995_1246_1_12 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 (ec53995_1246_1_13 p) ec53995_1246_1_154 (ec53995_1246_1_32 p)))

private theorem ec53995_1246_1_180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_1246_1_50 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec53995_1246_1_24 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_59 ec53995_1246_1_60) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec53995_1246_1_24 p)) (ec53995_1246_1_50 p) ec53995_1246_1_59 ec53995_1246_1_60 (ec53995_1246_1_146 p (ec53995_1246_1_24 p) ec53995_1246_1_56 (nat_lit 50) (ec53995_1246_1_140 p (nat_lit 1) (ec53995_1246_1_24 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 170080551252)) (ec53995_1246_1_166 p))) (ec53995_1246_1_144 p ec53995_1246_1_9 (ec53995_1246_1_50 p) (ec53995_1246_1_48 p) (ec53995_1246_1_164 p))

private theorem ec53995_1246_1_181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_59 ec53995_1246_1_60) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_180 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_1246_1_12 p) ec53995_1246_1_10 ((by decide +kernel))).2.2.1

private theorem ec53995_1246_1_182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_96) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_96 Bool.false (nat_lit 838860543) (ec53995_1246_1_179 p)

private theorem ec53995_1246_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec53995_1246_1_95) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_95 Bool.false (nat_lit 16777215) (ec53995_1246_1_181 p)

private theorem ec53995_1246_1_184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_106 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_97 ec53995_1246_1_106) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_97 ec53995_1246_1_106 Bool.false Bool.false (ec53995_1246_1_183 p)

private theorem ec53995_1246_1_185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_1246_1_50 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1246_1_44 p) ec53995_1246_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_69 ec53995_1246_1_109) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_151 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_1246_1_50 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1246_1_44 p) ec53995_1246_1_25) ec53995_1246_1_69 ec53995_1246_1_109 (ec53995_1246_1_146 p (ec53995_1246_1_50 p) ec53995_1246_1_64 (nat_lit 65536) (ec53995_1246_1_140 p ec53995_1246_1_9 (ec53995_1246_1_50 p) (ec53995_1246_1_48 p) (ec53995_1246_1_164 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1246_1_142 p) (ec53995_1246_1_44 p) ec53995_1246_1_25 ec53995_1246_1_92 ec53995_1246_1_66 (ec53995_1246_1_144 p ec53995_1246_1_47 (ec53995_1246_1_44 p) (ec53995_1246_1_136 p) (ec53995_1246_1_143 p)) (ec53995_1246_1_150 p ec53995_1246_1_17 ec53995_1246_1_58 (nat_lit 1048576) (ec53995_1246_1_167 p)))

private theorem ec53995_1246_1_186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_69 ec53995_1246_1_109) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_185 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53995_1246_1_44 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53995_1246_1_12 p) ec53995_1246_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 25))).1)

private theorem ec53995_1246_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 255)) ec53995_1246_1_121) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_121 Bool.true (nat_lit 255) (ec53995_1246_1_186 p)

private theorem ec53995_1246_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_110 ec53995_1246_1_117) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_110 ec53995_1246_1_117 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_108 Bool.false (nat_lit 5033163263) (ec53995_1246_1_149 p ec53995_1246_1_42 ec53995_1246_1_6 ec53995_1246_1_76 ec53995_1246_1_82 (ec53995_1246_1_161 p) (ec53995_1246_1_144 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1246_1_147 p ec53995_1246_1_115 Bool.false (nat_lit 838860543) (ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_1246_1_8) ec53995_1246_1_5 ec53995_1246_1_88 ec53995_1246_1_84 (ec53995_1246_1_146 p ec53995_1246_1_8 ec53995_1246_1_86 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (ec53995_1246_1_144 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec53995_1246_1_189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_120 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_122 ec53995_1246_1_120) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_122 ec53995_1246_1_120 Bool.true Bool.true (ec53995_1246_1_187 p)

private theorem ec53995_1246_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_72 ec53995_1246_1_104) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_72 ec53995_1246_1_104 Bool.true Bool.true (ec53995_1246_1_147 p ec53995_1246_1_62 Bool.true (nat_lit 11262620224) (ec53995_1246_1_151 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_17 (nat_lit 0) ec53995_1246_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1246_1_142 p)) (ec53995_1246_1_167 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_1246_1_177 p)

private theorem ec53995_1246_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_114 ec53995_1246_1_101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_114 ec53995_1246_1_101 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_113 Bool.false (nat_lit 19660793) (ec53995_1246_1_148 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_1246_1_8) ec53995_1246_1_78 ec53995_1246_1_90 (ec53995_1246_1_146 p ec53995_1246_1_42 ec53995_1246_1_76 (nat_lit 594) (ec53995_1246_1_161 p)) (ec53995_1246_1_150 p ec53995_1246_1_8 ec53995_1246_1_87 (nat_lit 256) (ec53995_1246_1_144 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (ec53995_1246_1_175 p)

private theorem ec53995_1246_1_192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_128 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_129 ec53995_1246_1_128) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_129 ec53995_1246_1_128 Bool.false Bool.true (ec53995_1246_1_191 p)

private theorem ec53995_1246_1_193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_97 ec53995_1246_1_106) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_184 p (ec53995_1246_1_147 p ec53995_1246_1_102 Bool.false (nat_lit 838860543) (ec53995_1246_1_149 p ec53995_1246_1_7 ec53995_1246_1_31 ec53995_1246_1_77 ec53995_1246_1_71 (ec53995_1246_1_140 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p)) (ec53995_1246_1_144 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_1246_1_26 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_1246_1_15)))

private theorem ec53995_1246_1_194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_125 ec53995_1246_1_131) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_178 p (ec53995_1246_1_188 p)

private theorem ec53995_1246_1_195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_119 ec53995_1246_1_126) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_119 ec53995_1246_1_126 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_118 Bool.false (nat_lit 255) (ec53995_1246_1_149 p (ec53995_1246_1_44 p) (ec53995_1246_1_51 p) ec53995_1246_1_93 ec53995_1246_1_89 (ec53995_1246_1_140 p ec53995_1246_1_47 (ec53995_1246_1_44 p) (ec53995_1246_1_136 p) (ec53995_1246_1_143 p)) (ec53995_1246_1_144 p ec53995_1246_1_43 (ec53995_1246_1_51 p) (ec53995_1246_1_133 p) (ec53995_1246_1_155 p)) (ec53995_1246_1_46 p).2)) (ec53995_1246_1_193 p)

private theorem ec53995_1246_1_196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_139 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_137 ec53995_1246_1_139) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_137 ec53995_1246_1_139 Bool.false Bool.true (ec53995_1246_1_194 p)

private theorem ec53995_1246_1_197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_122 ec53995_1246_1_120) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_189 p (ec53995_1246_1_190 p)

private theorem ec53995_1246_1_198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_135 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_134 ec53995_1246_1_135) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_134 ec53995_1246_1_135 Bool.true Bool.false (ec53995_1246_1_197 p)

private theorem ec53995_1246_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_134 ec53995_1246_1_135) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_198 p (ec53995_1246_1_195 p)

private theorem ec53995_1246_1_200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) ec53995_1246_1_153 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_152 ec53995_1246_1_153) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_152 ec53995_1246_1_153 Bool.true Bool.true (ec53995_1246_1_199 p)

private theorem ec53995_1246_1_201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec53995_1246_1_12 p) (ec53995_1246_1_45 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec53995_1246_1_12 p) (ec53995_1246_1_45 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (Nat.add ec53995_1246_1_152 ec53995_1246_1_153) (ec53995_1246_1_200 p (ec53995_1246_1_196 p (ec53995_1246_1_192 p (ec53995_1246_1_145 p ec53995_1246_1_107 ec53995_1246_1_98 Bool.true Bool.false (ec53995_1246_1_147 p ec53995_1246_1_105 Bool.true (nat_lit 255) (ec53995_1246_1_151 p (ec53995_1246_1_51 p) (ec53995_1246_1_24 p) ec53995_1246_1_91 ec53995_1246_1_55 (ec53995_1246_1_140 p ec53995_1246_1_43 (ec53995_1246_1_51 p) (ec53995_1246_1_133 p) (ec53995_1246_1_155 p)) (ec53995_1246_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53995_1246_1_45 p) (ec53995_1246_1_12 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53995_1246_1_12 p) (ec53995_1246_1_45 p) h) (ec53995_1246_1_46 p).1))) (ec53995_1246_1_182 p))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem base_le_Q : (p.B : ℝ) ≤ Q p := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53995_1246_1_12 p) (ec53995_1246_1_45 p)) (ec53995_1246_1_201 p))

private theorem ec53995_1334_1_18 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_1334_1_13) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_1334_1_13 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_1334_1_13

private theorem ec53995_1334_1_24 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1334_1_10 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1334_1_10 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1334_1_10 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1334_1_10 p) → @LE.le Real Real.instLE (ec53995_1334_1_10 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_1334_1_10 p)

private theorem ec53995_1334_1_30 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_1334_1_40 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_1334_1_13) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_1334_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_1334_1_52 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1334_1_10 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) ec53995_1334_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) ec53995_1334_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1334_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1334_1_10 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1334_1_10 p) → @LE.le Real Real.instLE (ec53995_1334_1_10 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1334_1_10 p) ec53995_1334_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1334_1_24 p ec53995_1334_1_16 ((by decide +kernel))).2

private theorem ec53995_1334_1_63 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_1334_1_62 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1334_1_62 p))) (ec53995_1334_1_62 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1334_1_62 p)

private theorem ec53995_1334_1_92 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68 ec53995_1334_1_17 ec53995_1334_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68

private theorem ec53995_1334_1_93 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1334_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68

private theorem ec53995_1334_1_94 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1334_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68

private theorem ec53995_1334_1_138 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68 ec53995_1334_1_2 ec53995_1334_1_44 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68 ec53995_1334_1_2 ec53995_1334_1_31 ec53995_1334_1_44 ec53995_1334_1_92

private theorem ec53995_1334_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1334_1_36 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p)

private theorem ec53995_1334_1_146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) ec53995_1334_1_36 (ec53995_1334_1_143 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p)

private theorem ec53995_1334_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p)

private theorem ec53995_1334_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1334_1_36 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p)

private theorem ec53995_1334_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_145 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_145 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_145 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1334_1_145 p)

private theorem ec53995_1334_1_164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1334_1_66 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)

private theorem ec53995_1334_1_165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_66 (ec53995_1334_1_163 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)

private theorem ec53995_1334_1_166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)

private theorem ec53995_1334_1_167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1334_1_66 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)

private theorem ec53995_1334_1_169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1334_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1334_1_168 p)

private theorem ec53995_1334_1_177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) ec53995_1334_1_28 (ec53995_1334_1_139 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_147 p ec53995_1334_1_28 (ec53995_1334_1_62 p) (ec53995_1334_1_139 p) (ec53995_1334_1_146 p)

private theorem ec53995_1334_1_180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) ec53995_1334_1_15 (ec53995_1334_1_116 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_147 p ec53995_1334_1_15 (ec53995_1334_1_72 p) (ec53995_1334_1_116 p) (ec53995_1334_1_177 p)

private theorem ec53995_1334_1_181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) ec53995_1334_1_3 (ec53995_1334_1_86 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_147 p ec53995_1334_1_3 (ec53995_1334_1_61 p) (ec53995_1334_1_86 p) (ec53995_1334_1_180 p)

private theorem ec53995_1334_1_182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_60 (ec53995_1334_1_162 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_60 ec53995_1334_1_8 (ec53995_1334_1_162 p) (ec53995_1334_1_165 p)

private theorem ec53995_1334_1_183 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1334_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_1334_1_17 ec53995_1334_1_68 (Nat.add ec53995_1334_1_46 ec53995_1334_1_57) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1334_1_31 (nat_lit 0) (ec53995_1334_1_19 ec53995_1334_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_1334_1_90) (ec53995_1334_1_94 ec53995_1334_1_2 ec53995_1334_1_31 ec53995_1334_1_44 ec53995_1334_1_92) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1334_1_90 ec53995_1334_1_46 ec53995_1334_1_57 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1334_1_90 ec53995_1334_1_32 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1334_1_90 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1334_1_21 (nat_lit 0) ec53995_1334_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_1334_1_90) (ec53995_1334_1_93 (nat_lit 1) ec53995_1334_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1334_1_138) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1334_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_1334_1_21) ec53995_1334_1_31 ec53995_1334_1_35 ec53995_1334_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1334_1_90 ec53995_1334_1_21 ec53995_1334_1_25 (nat_lit 1000000) (ec53995_1334_1_94 (nat_lit 1) ec53995_1334_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1334_1_138)) (ec53995_1334_1_93 ec53995_1334_1_2 ec53995_1334_1_31 ec53995_1334_1_44 ec53995_1334_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_1334_1_31 ec53995_1334_1_21 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_1334_1_18)))

private theorem ec53995_1334_1_184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1334_1_11 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1334_1_31 (ec53995_1334_1_11 p) ec53995_1334_1_183 (ec53995_1334_1_40 p)

private theorem ec53995_1334_1_185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_56 (ec53995_1334_1_159 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_56 ec53995_1334_1_6 (ec53995_1334_1_159 p) (ec53995_1334_1_182 p)

private theorem ec53995_1334_1_186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_54 (ec53995_1334_1_158 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_54 ec53995_1334_1_7 (ec53995_1334_1_158 p) (ec53995_1334_1_185 p)

private theorem ec53995_1334_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_49 (ec53995_1334_1_156 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_49 (ec53995_1334_1_26 p) (ec53995_1334_1_156 p) (ec53995_1334_1_186 p)

private theorem ec53995_1334_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_47 (ec53995_1334_1_151 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_47 ec53995_1334_1_38 (ec53995_1334_1_151 p) (ec53995_1334_1_187 p)

private theorem ec53995_1334_1_189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_43 (ec53995_1334_1_142 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_43 (ec53995_1334_1_67 p) (ec53995_1334_1_142 p) (ec53995_1334_1_188 p)

private theorem ec53995_1334_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_34 (ec53995_1334_1_120 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_34 (ec53995_1334_1_70 p) (ec53995_1334_1_120 p) (ec53995_1334_1_189 p)

private theorem ec53995_1334_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_23 (ec53995_1334_1_101 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_23 ec53995_1334_1_59 (ec53995_1334_1_101 p) (ec53995_1334_1_190 p)

private theorem ec53995_1334_1_192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1334_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1334_1_66 ec53995_1334_1_23) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_164 p ec53995_1334_1_23 ec53995_1334_1_59 (ec53995_1334_1_101 p) (ec53995_1334_1_190 p)

private theorem ec53995_1334_1_193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p)) (ec53995_1334_1_29 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1334_1_66 ec53995_1334_1_14) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_167 p ec53995_1334_1_14 (ec53995_1334_1_29 p) ec53995_1334_1_58 (ec53995_1334_1_191 p)

private theorem ec53995_1334_1_194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_14 ec53995_1334_1_58 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_14 (ec53995_1334_1_29 p) ec53995_1334_1_58 (ec53995_1334_1_191 p)

private theorem ec53995_1334_1_195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) ec53995_1334_1_1 ec53995_1334_1_42 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_166 p ec53995_1334_1_1 ec53995_1334_1_9 ec53995_1334_1_42 (ec53995_1334_1_194 p)

private theorem ec53995_1334_1_196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.mul (Nat.succ (nat_lit 1172)) ec53995_1334_1_117) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_173 p ec53995_1334_1_117 Bool.true (nat_lit 1172) (ec53995_1334_1_169 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_1334_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_1334_1_59) ec53995_1334_1_77 ec53995_1334_1_98 (ec53995_1334_1_175 p ec53995_1334_1_21 ec53995_1334_1_76 (nat_lit 69) (ec53995_1334_1_164 p (nat_lit 1) ec53995_1334_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196404)) (ec53995_1334_1_195 p))) (ec53995_1334_1_174 p ec53995_1334_1_59 ec53995_1334_1_95 (nat_lit 100) (ec53995_1334_1_167 p ec53995_1334_1_23 ec53995_1334_1_59 (ec53995_1334_1_101 p) (ec53995_1334_1_190 p))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)

private theorem ec53995_1334_1_197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) ec53995_1334_1_141 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_122 ec53995_1334_1_141) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_122 ec53995_1334_1_141 Bool.false Bool.true (ec53995_1334_1_173 p ec53995_1334_1_118 Bool.false (nat_lit 137) (ec53995_1334_1_170 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_1334_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_1334_1_9) ec53995_1334_1_100 ec53995_1334_1_84 (ec53995_1334_1_175 p ec53995_1334_1_59 ec53995_1334_1_89 (nat_lit 594) (ec53995_1334_1_192 p)) (ec53995_1334_1_174 p ec53995_1334_1_9 ec53995_1334_1_81 (nat_lit 256) (ec53995_1334_1_167 p ec53995_1334_1_1 ec53995_1334_1_9 ec53995_1334_1_42 (ec53995_1334_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1))

private theorem ec53995_1334_1_198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_134 ec53995_1334_1_133) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_134 ec53995_1334_1_133 Bool.false Bool.false (ec53995_1334_1_173 p ec53995_1334_1_130 Bool.false (nat_lit 35327) (ec53995_1334_1_171 p ec53995_1334_1_59 ec53995_1334_1_6 ec53995_1334_1_89 ec53995_1334_1_110 (ec53995_1334_1_192 p) (ec53995_1334_1_167 p ec53995_1334_1_56 ec53995_1334_1_6 (ec53995_1334_1_159 p) (ec53995_1334_1_182 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1334_1_173 p ec53995_1334_1_131 Bool.false (nat_lit 5887) (ec53995_1334_1_171 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_1334_1_9) ec53995_1334_1_8 ec53995_1334_1_85 ec53995_1334_1_113 (ec53995_1334_1_175 p ec53995_1334_1_9 ec53995_1334_1_79 (nat_lit 6) (ec53995_1334_1_164 p ec53995_1334_1_1 ec53995_1334_1_9 ec53995_1334_1_42 (ec53995_1334_1_194 p))) (ec53995_1334_1_167 p ec53995_1334_1_60 ec53995_1334_1_8 (ec53995_1334_1_162 p) (ec53995_1334_1_165 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec53995_1334_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_127 ec53995_1334_1_137) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_127 ec53995_1334_1_137 Bool.false Bool.false (ec53995_1334_1_173 p ec53995_1334_1_123 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1334_1_168 p) (ec53995_1334_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53995_1334_1_29 p)) ec53995_1334_1_102 ec53995_1334_1_88 (ec53995_1334_1_164 p ec53995_1334_1_43 (ec53995_1334_1_67 p) (ec53995_1334_1_142 p) (ec53995_1334_1_188 p)) (ec53995_1334_1_174 p (ec53995_1334_1_29 p) ec53995_1334_1_83 (nat_lit 4) (ec53995_1334_1_193 p)) (ec53995_1334_1_24 p ec53995_1334_1_12 ((by decide +kernel))).2.2.1)) (ec53995_1334_1_173 p ec53995_1334_1_135 Bool.false (nat_lit 5887) (ec53995_1334_1_171 p ec53995_1334_1_7 ec53995_1334_1_38 ec53995_1334_1_108 ec53995_1334_1_105 (ec53995_1334_1_164 p ec53995_1334_1_54 ec53995_1334_1_7 (ec53995_1334_1_158 p) (ec53995_1334_1_185 p)) (ec53995_1334_1_167 p ec53995_1334_1_47 ec53995_1334_1_38 (ec53995_1334_1_151 p) (ec53995_1334_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_1334_1_31 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_1334_1_18)))

private theorem ec53995_1334_1_200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_87 ec53995_1334_1_119) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_87 ec53995_1334_1_119 Bool.true Bool.true (ec53995_1334_1_173 p ec53995_1334_1_80 Bool.true (nat_lit 80936) (ec53995_1334_1_169 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1334_1_21 (nat_lit 0) ec53995_1334_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1334_1_168 p)) (ec53995_1334_1_167 p (nat_lit 1) ec53995_1334_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196404)) (ec53995_1334_1_195 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_1334_1_196 p)

private theorem ec53995_1334_1_201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_152 ec53995_1334_1_155) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_152 ec53995_1334_1_155 Bool.false Bool.false (ec53995_1334_1_173 p ec53995_1334_1_150 Bool.false (nat_lit 5887) (ec53995_1334_1_171 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1334_1_20 ec53995_1334_1_8) ec53995_1334_1_7 ec53995_1334_1_140 ec53995_1334_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1334_1_168 p) ec53995_1334_1_20 ec53995_1334_1_8 ec53995_1334_1_112 ec53995_1334_1_114 (ec53995_1334_1_175 p ec53995_1334_1_6 ec53995_1334_1_111 (nat_lit 6) (ec53995_1334_1_164 p ec53995_1334_1_56 ec53995_1334_1_6 (ec53995_1334_1_159 p) (ec53995_1334_1_182 p))) (ec53995_1334_1_164 p ec53995_1334_1_60 ec53995_1334_1_8 (ec53995_1334_1_162 p) (ec53995_1334_1_165 p))) (ec53995_1334_1_167 p ec53995_1334_1_54 ec53995_1334_1_7 (ec53995_1334_1_158 p) (ec53995_1334_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))))) (ec53995_1334_1_198 p)

private theorem ec53995_1334_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) ec53995_1334_1_161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_176 ec53995_1334_1_161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_176 ec53995_1334_1_161 Bool.false Bool.false (ec53995_1334_1_201 p)

private theorem ec53995_1334_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_124 ec53995_1334_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_124 ec53995_1334_1_154 Bool.false Bool.false (ec53995_1334_1_173 p ec53995_1334_1_121 Bool.false (nat_lit 127) (ec53995_1334_1_171 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec53995_1334_1_29 p)) (ec53995_1334_1_70 p) ec53995_1334_1_91 ec53995_1334_1_97 (ec53995_1334_1_175 p (ec53995_1334_1_29 p) ec53995_1334_1_82 (nat_lit 50) (ec53995_1334_1_164 p ec53995_1334_1_14 (ec53995_1334_1_29 p) ec53995_1334_1_58 (ec53995_1334_1_191 p))) (ec53995_1334_1_167 p ec53995_1334_1_34 (ec53995_1334_1_70 p) (ec53995_1334_1_120 p) (ec53995_1334_1_189 p)) (ec53995_1334_1_52 p).2.1)) (ec53995_1334_1_199 p)

private theorem ec53995_1334_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_122 ec53995_1334_1_141) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_197 p (ec53995_1334_1_200 p)

private theorem ec53995_1334_1_205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) ec53995_1334_1_160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_157 ec53995_1334_1_160) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_157 ec53995_1334_1_160 Bool.true Bool.false (ec53995_1334_1_204 p)

private theorem ec53995_1334_1_206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_157 ec53995_1334_1_160) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_205 p (ec53995_1334_1_203 p)

private theorem ec53995_1334_1_207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) ec53995_1334_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1334_1_168 p) (Nat.add ec53995_1334_1_178 ec53995_1334_1_179) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1334_1_172 p ec53995_1334_1_178 ec53995_1334_1_179 Bool.true Bool.false (ec53995_1334_1_206 p)

private theorem ec53995_1334_1_208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec53995_1334_1_65 p) (ec53995_1334_1_64 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec53995_1334_1_65 p) (ec53995_1334_1_64 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1196404) ec53995_1334_1_66 (ec53995_1334_1_163 p) (Nat.add ec53995_1334_1_178 ec53995_1334_1_179) (ec53995_1334_1_207 p (ec53995_1334_1_202 p (ec53995_1334_1_172 p ec53995_1334_1_136 ec53995_1334_1_153 Bool.false Bool.false (ec53995_1334_1_173 p ec53995_1334_1_132 Bool.false (nat_lit 5887) (ec53995_1334_1_170 p ec53995_1334_1_38 (ec53995_1334_1_26 p) ec53995_1334_1_104 ec53995_1334_1_106 (ec53995_1334_1_164 p ec53995_1334_1_47 ec53995_1334_1_38 (ec53995_1334_1_151 p) (ec53995_1334_1_187 p)) (ec53995_1334_1_167 p ec53995_1334_1_49 (ec53995_1334_1_26 p) (ec53995_1334_1_156 p) (ec53995_1334_1_186 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1334_1_31 (ec53995_1334_1_11 p) (ec53995_1334_1_40 p) ec53995_1334_1_183))) (ec53995_1334_1_172 p ec53995_1334_1_129 ec53995_1334_1_128 Bool.false Bool.false (ec53995_1334_1_173 p ec53995_1334_1_126 Bool.false (nat_lit 5887) (ec53995_1334_1_170 p (ec53995_1334_1_26 p) (ec53995_1334_1_29 p) ec53995_1334_1_107 ec53995_1334_1_83 (ec53995_1334_1_164 p ec53995_1334_1_49 (ec53995_1334_1_26 p) (ec53995_1334_1_156 p) (ec53995_1334_1_186 p)) (ec53995_1334_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_1334_1_11 p) (ec53995_1334_1_10 p) (ec53995_1334_1_30 p) (ec53995_1334_1_184 p)))) (ec53995_1334_1_173 p ec53995_1334_1_125 Bool.false (nat_lit 127) (ec53995_1334_1_170 p (ec53995_1334_1_70 p) (ec53995_1334_1_67 p) ec53995_1334_1_96 ec53995_1334_1_103 (ec53995_1334_1_164 p ec53995_1334_1_34 (ec53995_1334_1_70 p) (ec53995_1334_1_120 p) (ec53995_1334_1_189 p)) (ec53995_1334_1_167 p ec53995_1334_1_43 (ec53995_1334_1_67 p) (ec53995_1334_1_142 p) (ec53995_1334_1_188 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec53995_1334_1_62 p) (ec53995_1334_1_61 p) ((ec53995_1334_1_52 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1334_1_11 p) (ec53995_1334_1_10 p) (ec53995_1334_1_184 p) (ec53995_1334_1_30 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec53995_1334_1_36 (ec53995_1334_1_143 p) (Nat.add ec53995_1334_1_99 ec53995_1334_1_115) (ec53995_1334_1_62 p) (ec53995_1334_1_61 p) (ec53995_1334_1_37 ec53995_1334_1_28) (ec53995_1334_1_39 ec53995_1334_1_3) (ec53995_1334_1_144 p ec53995_1334_1_28 (ec53995_1334_1_62 p) (ec53995_1334_1_139 p) (ec53995_1334_1_146 p)) (ec53995_1334_1_148 p ec53995_1334_1_3 (ec53995_1334_1_61 p) (ec53995_1334_1_86 p) (ec53995_1334_1_180 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec53995_1334_1_149 p ec53995_1334_1_99 ec53995_1334_1_115 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1334_1_145 p) (ec53995_1334_1_62 p) (ec53995_1334_1_72 p) ec53995_1334_1_53 ec53995_1334_1_51 (ec53995_1334_1_148 p ec53995_1334_1_28 (ec53995_1334_1_62 p) (ec53995_1334_1_139 p) (ec53995_1334_1_146 p)) (ec53995_1334_1_144 p ec53995_1334_1_15 (ec53995_1334_1_72 p) (ec53995_1334_1_116 p) (ec53995_1334_1_177 p)) (ec53995_1334_1_63 p).2) (ec53995_1334_1_149 p ec53995_1334_1_74 ec53995_1334_1_78 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1334_1_145 p) (ec53995_1334_1_75 p) (ec53995_1334_1_61 p) ec53995_1334_1_41 ec53995_1334_1_48 (ec53995_1334_1_148 p (nat_lit 1) (ec53995_1334_1_75 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53995_1334_1_181 p)) (ec53995_1334_1_144 p ec53995_1334_1_3 (ec53995_1334_1_61 p) (ec53995_1334_1_86 p) (ec53995_1334_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1334_1_61 p)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1334_1_145 p) (ec53995_1334_1_72 p) (ec53995_1334_1_75 p) ec53995_1334_1_50 ec53995_1334_1_45 (ec53995_1334_1_148 p ec53995_1334_1_15 (ec53995_1334_1_72 p) (ec53995_1334_1_116 p) (ec53995_1334_1_177 p)) (ec53995_1334_1_144 p (nat_lit 1) (ec53995_1334_1_75 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53995_1334_1_181 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53995_1334_1_64 p) (ec53995_1334_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53995_1334_1_65 p) (ec53995_1334_1_64 p) h) (ec53995_1334_1_63 p).1)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cells_le_Q : exp ((p.B : ℝ) ^ 4) ≤ Q p := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53995_1334_1_65 p) (ec53995_1334_1_64 p)) (ec53995_1334_1_208 p))

private theorem ec53995_1404_1_5 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).1.2

private theorem ec53995_1404_1_25 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1404_1_5 p).2.2

private theorem ec53995_1404_1_36 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec53995_1404_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_1404_1_45) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_1404_1_45 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_1404_1_45

private theorem ec53995_1404_1_93 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_1404_1_103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (ec53995_1404_1_5 p).1

private theorem ec53995_1404_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1404_1_79), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 s ec53995_1404_1_79 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53995_1404_1_79

private theorem ec53995_1404_1_119 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1404_1_79) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53995_1404_1_79 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53995_1404_1_79

private theorem ec53995_1404_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1404_1_79) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53995_1404_1_79

private theorem ec53995_1404_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1404_1_79) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53995_1404_1_79

private theorem ec53995_1404_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1404_1_79) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53995_1404_1_79

private theorem ec53995_1404_1_154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_35 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_35 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_1404_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_1404_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_35 p) → @LE.le Real Real.instLE (ec53995_1404_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_35 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_35 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)).2.2.2.2

private theorem ec53995_1404_1_157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_1404_1_45) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_1404_1_45 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).1.1

private theorem ec53995_1404_1_182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (ec53995_1404_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_1404_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_35 p) → @LE.le Real Real.instLE (ec53995_1404_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_35 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1404_1_35 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_35 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1404_1_154 p).2.2

private theorem ec53995_1404_1_183 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_1404_1_185 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_1404_1_230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_43 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_43 p) ec53995_1404_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_43 p) ec53995_1404_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1404_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_43 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_43 p) → @LE.le Real Real.instLE (ec53995_1404_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_43 p) ec53995_1404_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_1404_1_43 p) ec53995_1404_1_31 ((by decide +kernel))).2

private theorem ec53995_1404_1_233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_43 p) ec53995_1404_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1404_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_43 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1404_1_230 p).2.1

private theorem ec53995_1404_1_249 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_1404_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_1404_1_96 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_1404_1_56

private theorem ec53995_1404_1_268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_1404_1_262 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1404_1_262 p))) (ec53995_1404_1_262 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1404_1_262 p)

private theorem ec53995_1404_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_1404_1_262 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1404_1_268 p).1

private theorem ec53995_1404_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_214 p) ec53995_1404_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1404_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_214 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1404_1_214 p) → @LE.le Real Real.instLE (ec53995_1404_1_214 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_214 p) ec53995_1404_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_1404_1_214 p) ec53995_1404_1_44 ((by decide +kernel))).2.2

private theorem ec53995_1404_1_331 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280

private theorem ec53995_1404_1_339 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280 ec53995_1404_1_29 ec53995_1404_1_280 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280

private theorem ec53995_1404_1_344 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280

private theorem ec53995_1404_1_376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327

private theorem ec53995_1404_1_378 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327

private theorem ec53995_1404_1_379 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327

private theorem ec53995_1404_1_380 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 ec53995_1404_1_74 ec53995_1404_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327

private theorem ec53995_1404_1_382 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_377 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1404_1_377

private theorem ec53995_1404_1_383 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_377

private theorem ec53995_1404_1_384 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_377 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_377 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1404_1_377

private theorem ec53995_1404_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371

private theorem ec53995_1404_1_389 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371 ec53995_1404_1_41 ec53995_1404_1_371 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371

private theorem ec53995_1404_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371

private theorem ec53995_1404_1_392 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_391 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1404_1_391

private theorem ec53995_1404_1_393 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_391

private theorem ec53995_1404_1_394 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_79 d) :=
  ec53995_1404_1_121 ec53995_1404_1_368

private theorem ec53995_1404_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_124 (ec53995_1404_1_372 p)

private theorem ec53995_1404_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_79 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_126 (ec53995_1404_1_372 p)

private theorem ec53995_1404_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_79 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_121 (ec53995_1404_1_372 p)

private theorem ec53995_1404_1_399 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 ec53995_1404_1_79 ec53995_1404_1_368 :=
  ec53995_1404_1_115 ec53995_1404_1_368

private theorem ec53995_1404_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) ec53995_1404_1_79 (ec53995_1404_1_372 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_115 (ec53995_1404_1_372 p)

private theorem ec53995_1404_1_402 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 d t :=
  ec53995_1404_1_124 ec53995_1404_1_368

private theorem ec53995_1404_1_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_79 d) :=
  ec53995_1404_1_126 ec53995_1404_1_368

private theorem ec53995_1404_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_403 p)

private theorem ec53995_1404_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_403 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1404_1_403 p)

private theorem ec53995_1404_1_408 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_396

private theorem ec53995_1404_1_409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_396 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1404_1_396

private theorem ec53995_1404_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_79 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_121 (ec53995_1404_1_375 p)

private theorem ec53995_1404_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) ec53995_1404_1_79 (ec53995_1404_1_375 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_115 (ec53995_1404_1_375 p)

private theorem ec53995_1404_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_124 (ec53995_1404_1_375 p)

private theorem ec53995_1404_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_79 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_126 (ec53995_1404_1_375 p)

private theorem ec53995_1404_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_417 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1404_1_417 p)

private theorem ec53995_1404_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_417 p)

private theorem ec53995_1404_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_26 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)

private theorem ec53995_1404_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) ec53995_1404_1_26 (ec53995_1404_1_401 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)

private theorem ec53995_1404_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_26 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)

private theorem ec53995_1404_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_426 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_1404_1_426 p)

private theorem ec53995_1404_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1404_1_426 p)

private theorem ec53995_1404_1_437 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 ec53995_1404_1_128 ec53995_1404_1_387 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387

private theorem ec53995_1404_1_438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387

private theorem ec53995_1404_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387

private theorem ec53995_1404_1_440 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387

private theorem ec53995_1404_1_442 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1404_1_441

private theorem ec53995_1404_1_444 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1404_1_441

private theorem ec53995_1404_1_445 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_441

private theorem ec53995_1404_1_446 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_441

private theorem ec53995_1404_1_447 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1404_1_441

private theorem ec53995_1404_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410

private theorem ec53995_1404_1_451 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 ec53995_1404_1_67 ec53995_1404_1_411 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411

private theorem ec53995_1404_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411

private theorem ec53995_1404_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411

private theorem ec53995_1404_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410

private theorem ec53995_1404_1_455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411

private theorem ec53995_1404_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410

private theorem ec53995_1404_1_458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 ec53995_1404_1_68 ec53995_1404_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410

private theorem ec53995_1404_1_459 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_456

private theorem ec53995_1404_1_460 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_450 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1404_1_450

private theorem ec53995_1404_1_461 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_456 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1404_1_456

private theorem ec53995_1404_1_462 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_456 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_456 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1404_1_456

private theorem ec53995_1404_1_463 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_450

private theorem ec53995_1404_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_426 p) ec53995_1404_1_104 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_426 p) (Nat.mul (Nat.succ n) ec53995_1404_1_104) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_426 p) ec53995_1404_1_104

private theorem ec53995_1404_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p)

private theorem ec53995_1404_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_70 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p)

private theorem ec53995_1404_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_70 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p)

private theorem ec53995_1404_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) ec53995_1404_1_70 (ec53995_1404_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p)

private theorem ec53995_1404_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_472 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_472 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_472 p)

private theorem ec53995_1404_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_472 p)

private theorem ec53995_1404_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_472 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_472 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1404_1_472 p)

private theorem ec53995_1404_1_491 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1404_1_57) ec53995_1404_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1404_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_1404_1_57)) (Nat.mul n ec53995_1404_1_163) :=
  ec53995_1404_1_446 ec53995_1404_1_57 ec53995_1404_1_163

private theorem ec53995_1404_1_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280 ec53995_1404_1_1 ec53995_1404_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280 ec53995_1404_1_1 ec53995_1404_1_96 ec53995_1404_1_153 ec53995_1404_1_339

private theorem ec53995_1404_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_426 p) ec53995_1404_1_179 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_426 p) ec53995_1404_1_244 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_426 p) (Nat.add ec53995_1404_1_179 ec53995_1404_1_244) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_426 p) ec53995_1404_1_179 ec53995_1404_1_244

private theorem ec53995_1404_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_137 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)

private theorem ec53995_1404_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)

private theorem ec53995_1404_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) ec53995_1404_1_137 (ec53995_1404_1_503 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)

private theorem ec53995_1404_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_137 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)

private theorem ec53995_1404_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_511 p)

private theorem ec53995_1404_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_511 p)

private theorem ec53995_1404_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_511 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1404_1_511 p)

private theorem ec53995_1404_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_511 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_511 p)

private theorem ec53995_1404_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_511 p)

private theorem ec53995_1404_1_524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 ec53995_1404_1_40 ec53995_1404_1_252 :=
  ec53995_1404_1_379 ec53995_1404_1_40 ec53995_1404_1_22 ec53995_1404_1_252 ec53995_1404_1_380

private theorem ec53995_1404_1_528 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371 ec53995_1404_1_11 ec53995_1404_1_164 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371 ec53995_1404_1_11 ec53995_1404_1_260 ec53995_1404_1_164 ec53995_1404_1_389

private theorem ec53995_1404_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) ec53995_1404_1_27 (ec53995_1404_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_395 p ec53995_1404_1_27 (ec53995_1404_1_76 p) (ec53995_1404_1_273 p) (ec53995_1404_1_400 p)

private theorem ec53995_1404_1_531 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 ec53995_1404_1_27 ec53995_1404_1_296 :=
  ec53995_1404_1_402 ec53995_1404_1_27 ec53995_1404_1_20 ec53995_1404_1_296 ec53995_1404_1_399

private theorem ec53995_1404_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) ec53995_1404_1_27 ec53995_1404_1_296 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_415 p ec53995_1404_1_27 (ec53995_1404_1_76 p) ec53995_1404_1_296 (ec53995_1404_1_414 p)

private theorem ec53995_1404_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) ec53995_1404_1_15 (ec53995_1404_1_140 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) ec53995_1404_1_15 (ec53995_1404_1_326 p) (ec53995_1404_1_140 p) (ec53995_1404_1_430 p)

private theorem ec53995_1404_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_1404_1_326 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_26 ec53995_1404_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_428 p ec53995_1404_1_15 (ec53995_1404_1_326 p) (ec53995_1404_1_140 p) (ec53995_1404_1_430 p)

private theorem ec53995_1404_1_537 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 ec53995_1404_1_75 ec53995_1404_1_333 :=
  ec53995_1404_1_438 ec53995_1404_1_75 ec53995_1404_1_20 ec53995_1404_1_333 ec53995_1404_1_437

private theorem ec53995_1404_1_541 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 ec53995_1404_1_33 ec53995_1404_1_255 :=
  ec53995_1404_1_457 ec53995_1404_1_33 ec53995_1404_1_260 ec53995_1404_1_255 ec53995_1404_1_458

private theorem ec53995_1404_1_542 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 ec53995_1404_1_28 ec53995_1404_1_253 :=
  ec53995_1404_1_453 ec53995_1404_1_28 ec53995_1404_1_260 ec53995_1404_1_253 ec53995_1404_1_451

private theorem ec53995_1404_1_544 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 ec53995_1404_1_9 ec53995_1404_1_174 :=
  ec53995_1404_1_379 ec53995_1404_1_9 ec53995_1404_1_24 ec53995_1404_1_174 ec53995_1404_1_524

private theorem ec53995_1404_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) ec53995_1404_1_32 (ec53995_1404_1_270 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_471 p ec53995_1404_1_32 (ec53995_1404_1_279 p) (ec53995_1404_1_270 p) (ec53995_1404_1_475 p)

private theorem ec53995_1404_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_372 p) ec53995_1404_1_10 ec53995_1404_1_150 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_395 p ec53995_1404_1_10 (ec53995_1404_1_78 p) ec53995_1404_1_150 (ec53995_1404_1_530 p)

private theorem ec53995_1404_1_550 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 ec53995_1404_1_368 ec53995_1404_1_10 ec53995_1404_1_150 :=
  ec53995_1404_1_402 ec53995_1404_1_10 ec53995_1404_1_141 ec53995_1404_1_150 ec53995_1404_1_531

private theorem ec53995_1404_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1404_1_79 (ec53995_1404_1_375 p) ec53995_1404_1_10 ec53995_1404_1_150 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_415 p ec53995_1404_1_10 ec53995_1404_1_141 ec53995_1404_1_150 (ec53995_1404_1_533 p)

private theorem ec53995_1404_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p)) (ec53995_1404_1_30 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_26 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_432 p (nat_lit 1) (ec53995_1404_1_30 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53995_1404_1_535 p)

private theorem ec53995_1404_1_560 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 ec53995_1404_1_12 ec53995_1404_1_155 :=
  ec53995_1404_1_457 ec53995_1404_1_12 ec53995_1404_1_22 ec53995_1404_1_155 ec53995_1404_1_541

private theorem ec53995_1404_1_561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 ec53995_1404_1_6 ec53995_1404_1_106 :=
  ec53995_1404_1_453 ec53995_1404_1_6 ec53995_1404_1_57 ec53995_1404_1_106 ec53995_1404_1_542

private theorem ec53995_1404_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63485452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63485452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63485452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_259 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)

private theorem ec53995_1404_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63485452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63485452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63485452) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)

private theorem ec53995_1404_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_259 (ec53995_1404_1_554 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)

private theorem ec53995_1404_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 ec53995_1404_1_39 ec53995_1404_1_254 :=
  ec53995_1404_1_438 ec53995_1404_1_39 ec53995_1404_1_24 ec53995_1404_1_254 ec53995_1404_1_537

private theorem ec53995_1404_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63485452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63485452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63485452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_259 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)

private theorem ec53995_1404_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_567 p)

private theorem ec53995_1404_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838233536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838233536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838233536) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)

private theorem ec53995_1404_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838233536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838233536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838233536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_245 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)

private theorem ec53995_1404_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838233536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838233536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838233536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_245 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)

private theorem ec53995_1404_1_579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_245 (ec53995_1404_1_557 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)

private theorem ec53995_1404_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_576 p)

private theorem ec53995_1404_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_576 p)

private theorem ec53995_1404_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_576 p)

private theorem ec53995_1404_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1404_1_576 p)

private theorem ec53995_1404_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1404_1_576 p)

private theorem ec53995_1404_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_576 p)

private theorem ec53995_1404_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) ec53995_1404_1_17 ec53995_1404_1_152 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_471 p ec53995_1404_1_17 (ec53995_1404_1_78 p) ec53995_1404_1_152 (ec53995_1404_1_545 p)

private theorem ec53995_1404_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) ec53995_1404_1_73 ec53995_1404_1_423 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_507 p ec53995_1404_1_73 (ec53995_1404_1_279 p) ec53995_1404_1_423 (ec53995_1404_1_509 p)

private theorem ec53995_1404_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) ec53995_1404_1_260 ec53995_1404_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1404_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_1404_1_260) (Nat.mul n ec53995_1404_1_318) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_571 p ec53995_1404_1_260 ec53995_1404_1_318

private theorem ec53995_1404_1_590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 ec53995_1404_1_13 ec53995_1404_1_146 :=
  ec53995_1404_1_438 ec53995_1404_1_13 ec53995_1404_1_23 ec53995_1404_1_146 ec53995_1404_1_565

private theorem ec53995_1404_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1404_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_128 (nat_lit 1)) :=
  ec53995_1404_1_440 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_1404_1_590

private theorem ec53995_1404_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) ec53995_1404_1_38 ec53995_1404_1_281 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_507 p ec53995_1404_1_38 ec53995_1404_1_260 ec53995_1404_1_281 (ec53995_1404_1_588 p)

private theorem ec53995_1404_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) ec53995_1404_1_2 ec53995_1404_1_168 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_507 p ec53995_1404_1_2 ec53995_1404_1_88 ec53995_1404_1_168 (ec53995_1404_1_594 p)

private theorem ec53995_1404_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_426 p) (Nat.add ec53995_1404_1_107 ec53995_1404_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1404_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53995_1404_1_30 p)) (ec53995_1404_1_326 p) ec53995_1404_1_107 ec53995_1404_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1404_1_426 p) (ec53995_1404_1_30 p) ec53995_1404_1_72 (nat_lit 1000) (ec53995_1404_1_428 p (nat_lit 1) (ec53995_1404_1_30 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53995_1404_1_535 p))) (ec53995_1404_1_432 p ec53995_1404_1_15 (ec53995_1404_1_326 p) (ec53995_1404_1_140 p) (ec53995_1404_1_430 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_1404_1_326 p) (ec53995_1404_1_30 p) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_1404_1_243 (ec53995_1404_1_30 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))

private theorem ec53995_1404_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p)) ec53995_1404_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_137 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_506 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3856920)) (ec53995_1404_1_596 p)

private theorem ec53995_1404_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_247 (ec53995_1404_1_548 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_247 ec53995_1404_1_20 (ec53995_1404_1_548 p) (ec53995_1404_1_564 p)

private theorem ec53995_1404_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)) (ec53995_1404_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_245 ec53995_1404_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_578 p ec53995_1404_1_234 (ec53995_1404_1_89 p) (ec53995_1404_1_551 p) (ec53995_1404_1_579 p)

private theorem ec53995_1404_1_601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_234 (ec53995_1404_1_551 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_234 (ec53995_1404_1_89 p) (ec53995_1404_1_551 p) (ec53995_1404_1_579 p)

private theorem ec53995_1404_1_602 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_96 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_1404_1_29 ec53995_1404_1_280 (Nat.add ec53995_1404_1_178 ec53995_1404_1_248) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_96 (nat_lit 0) (ec53995_1404_1_46 ec53995_1404_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_1404_1_332) (ec53995_1404_1_331 ec53995_1404_1_1 ec53995_1404_1_96 ec53995_1404_1_153 ec53995_1404_1_339) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1404_1_332 ec53995_1404_1_178 ec53995_1404_1_248 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1404_1_332 ec53995_1404_1_110 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_332 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_57 (nat_lit 0) ec53995_1404_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_1404_1_332) (ec53995_1404_1_344 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1404_1_501) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1404_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_1404_1_57) ec53995_1404_1_96 ec53995_1404_1_132 ec53995_1404_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1404_1_332 ec53995_1404_1_57 ec53995_1404_1_81 (nat_lit 1000000) (ec53995_1404_1_331 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1404_1_501)) (ec53995_1404_1_344 ec53995_1404_1_1 ec53995_1404_1_96 ec53995_1404_1_153 ec53995_1404_1_339) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_1404_1_96 ec53995_1404_1_57 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_1404_1_56)))

private theorem ec53995_1404_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_1404_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_30 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1404_1_96 (ec53995_1404_1_30 p) (ec53995_1404_1_157 p) ec53995_1404_1_602

private theorem ec53995_1404_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_30 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_96 (ec53995_1404_1_30 p) ec53995_1404_1_602 (ec53995_1404_1_157 p)

private theorem ec53995_1404_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_30 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1404_1_43 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_1404_1_30 p) (ec53995_1404_1_43 p) (ec53995_1404_1_103 p) (ec53995_1404_1_604 p)

private theorem ec53995_1404_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1404_1_43 p) ec53995_1404_1_31) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1404_1_230 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_30 p) (ec53995_1404_1_43 p) (ec53995_1404_1_604 p) (ec53995_1404_1_103 p))

private theorem ec53995_1404_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_239 (ec53995_1404_1_543 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_239 (ec53995_1404_1_76 p) (ec53995_1404_1_543 p) (ec53995_1404_1_599 p)

private theorem ec53995_1404_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_219 (ec53995_1404_1_546 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_219 (ec53995_1404_1_21 p) (ec53995_1404_1_546 p) (ec53995_1404_1_601 p)

private theorem ec53995_1404_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_326 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) ec53995_1404_1_347 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_326 p) (nat_lit 0) ec53995_1404_1_134 (ec53995_1404_1_435 p) (ec53995_1404_1_536 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec53995_1404_1_502 p Bool.false Bool.false (ec53995_1404_1_470 p Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1404_1_426 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_30 p) (nat_lit 0) ec53995_1404_1_62 (ec53995_1404_1_436 p) (ec53995_1404_1_553 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec53995_1404_1_597 p))) (ec53995_1404_1_25 p)

private theorem ec53995_1404_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_215 (ec53995_1404_1_532 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_215 ec53995_1404_1_141 (ec53995_1404_1_532 p) (ec53995_1404_1_607 p)

private theorem ec53995_1404_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_194 (ec53995_1404_1_540 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_194 (ec53995_1404_1_64 p) (ec53995_1404_1_540 p) (ec53995_1404_1_608 p)

private theorem ec53995_1404_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_186 (ec53995_1404_1_508 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_186 (ec53995_1404_1_279 p) (ec53995_1404_1_508 p) (ec53995_1404_1_610 p)

private theorem ec53995_1404_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_160 (ec53995_1404_1_534 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_160 (ec53995_1404_1_43 p) (ec53995_1404_1_534 p) (ec53995_1404_1_611 p)

private theorem ec53995_1404_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_165 ec53995_1404_1_494 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_165 (ec53995_1404_1_78 p) ec53995_1404_1_494 (ec53995_1404_1_612 p)

private theorem ec53995_1404_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)) (ec53995_1404_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_259 ec53995_1404_1_165) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_566 p ec53995_1404_1_165 (ec53995_1404_1_78 p) ec53995_1404_1_494 (ec53995_1404_1_612 p)

private theorem ec53995_1404_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_111 (ec53995_1404_1_525 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_111 (ec53995_1404_1_231 p) (ec53995_1404_1_525 p) (ec53995_1404_1_613 p)

private theorem ec53995_1404_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_113 ec53995_1404_1_466 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_113 ec53995_1404_1_22 ec53995_1404_1_466 (ec53995_1404_1_614 p)

private theorem ec53995_1404_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_77 (ec53995_1404_1_485 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_77 (ec53995_1404_1_354 p) (ec53995_1404_1_485 p) (ec53995_1404_1_616 p)

private theorem ec53995_1404_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_69 ec53995_1404_1_343 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_69 ec53995_1404_1_260 ec53995_1404_1_343 (ec53995_1404_1_617 p)

private theorem ec53995_1404_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1404_1_260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1404_1_259 ec53995_1404_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_562 p ec53995_1404_1_69 ec53995_1404_1_260 ec53995_1404_1_343 (ec53995_1404_1_617 p)

private theorem ec53995_1404_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p)) ec53995_1404_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_259 ec53995_1404_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_566 p ec53995_1404_1_69 ec53995_1404_1_260 ec53995_1404_1_343 (ec53995_1404_1_617 p)

private theorem ec53995_1404_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p)) (ec53995_1404_1_262 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1404_1_245 ec53995_1404_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_578 p ec53995_1404_1_34 (ec53995_1404_1_262 p) (ec53995_1404_1_385 p) (ec53995_1404_1_618 p)

private theorem ec53995_1404_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_34 (ec53995_1404_1_385 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_34 (ec53995_1404_1_262 p) (ec53995_1404_1_385 p) (ec53995_1404_1_618 p)

private theorem ec53995_1404_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_42 ec53995_1404_1_250 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_42 ec53995_1404_1_24 ec53995_1404_1_250 (ec53995_1404_1_619 p)

private theorem ec53995_1404_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) ec53995_1404_1_7 ec53995_1404_1_125 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_563 p ec53995_1404_1_7 ec53995_1404_1_57 ec53995_1404_1_125 (ec53995_1404_1_624 p)

private theorem ec53995_1404_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) ec53995_1404_1_8 (ec53995_1404_1_324 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_575 p ec53995_1404_1_8 ec53995_1404_1_57 (ec53995_1404_1_324 p) (ec53995_1404_1_623 p)

private theorem ec53995_1404_1_627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_441 (Nat.add ec53995_1404_1_346 ec53995_1404_1_504) (Bool.or Bool.true Bool.true) :=
  ec53995_1404_1_442 ec53995_1404_1_346 ec53995_1404_1_504 Bool.true Bool.true (ec53995_1404_1_444 ec53995_1404_1_314 Bool.true (nat_lit 38399) (ec53995_1404_1_445 ec53995_1404_1_92 ec53995_1404_1_52 ec53995_1404_1_206 ec53995_1404_1_220 (ec53995_1404_1_491 (nat_lit 69) ec53995_1404_1_593) (ec53995_1404_1_447 ec53995_1404_1_23 ec53995_1404_1_192 (nat_lit 100) (ec53995_1404_1_439 ec53995_1404_1_13 ec53995_1404_1_23 ec53995_1404_1_146 ec53995_1404_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53995_1404_1_67 ec53995_1404_1_411 (Nat.add ec53995_1404_1_316 ec53995_1404_1_295) ec53995_1404_1_92 ec53995_1404_1_52 (Nat.mul (nat_lit 69) ec53995_1404_1_177) (Nat.mul (nat_lit 100) ec53995_1404_1_105) (ec53995_1404_1_460 ec53995_1404_1_57 ec53995_1404_1_177 (nat_lit 69) (ec53995_1404_1_455 ec53995_1404_1_6 ec53995_1404_1_57 ec53995_1404_1_106 ec53995_1404_1_542)) (ec53995_1404_1_463 ec53995_1404_1_23 ec53995_1404_1_105 (nat_lit 100) (ec53995_1404_1_452 (nat_lit 1) ec53995_1404_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_1404_1_561)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1404_1_450 ec53995_1404_1_316 ec53995_1404_1_295 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_450 ec53995_1404_1_92 ec53995_1404_1_276 ec53995_1404_1_207 ec53995_1404_1_222 (ec53995_1404_1_463 ec53995_1404_1_57 ec53995_1404_1_166 (nat_lit 69) (ec53995_1404_1_452 ec53995_1404_1_6 ec53995_1404_1_57 ec53995_1404_1_106 ec53995_1404_1_542)) (ec53995_1404_1_460 ec53995_1404_1_260 ec53995_1404_1_209 (nat_lit 100) (ec53995_1404_1_455 ec53995_1404_1_28 ec53995_1404_1_260 ec53995_1404_1_253 ec53995_1404_1_451)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1404_1_450 ec53995_1404_1_277 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1404_1_450 ec53995_1404_1_260 ec53995_1404_1_23 ec53995_1404_1_197 ec53995_1404_1_123 (ec53995_1404_1_452 ec53995_1404_1_28 ec53995_1404_1_260 ec53995_1404_1_253 ec53995_1404_1_451) (ec53995_1404_1_455 (nat_lit 1) ec53995_1404_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_1404_1_561) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53995_1404_1_442 ec53995_1404_1_358 ec53995_1404_1_424 Bool.true Bool.false (ec53995_1404_1_444 ec53995_1404_1_334 Bool.true (nat_lit 99) (ec53995_1404_1_445 ec53995_1404_1_99 ec53995_1404_1_50 ec53995_1404_1_205 ec53995_1404_1_235 (ec53995_1404_1_491 (nat_lit 61479) ec53995_1404_1_593) (ec53995_1404_1_447 ec53995_1404_1_24 ec53995_1404_1_226 (nat_lit 6400) (ec53995_1404_1_439 ec53995_1404_1_39 ec53995_1404_1_24 ec53995_1404_1_254 ec53995_1404_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53995_1404_1_74 ec53995_1404_1_327 (Nat.add ec53995_1404_1_321 ec53995_1404_1_325) ec53995_1404_1_99 ec53995_1404_1_50 (Nat.mul (nat_lit 61479) ec53995_1404_1_114) (Nat.mul (nat_lit 6400) ec53995_1404_1_170) (ec53995_1404_1_382 ec53995_1404_1_57 ec53995_1404_1_114 (nat_lit 61479) (ec53995_1404_1_378 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_1404_1_544)) (ec53995_1404_1_383 ec53995_1404_1_24 ec53995_1404_1_170 (nat_lit 6400) (ec53995_1404_1_376 ec53995_1404_1_9 ec53995_1404_1_24 ec53995_1404_1_174 ec53995_1404_1_524)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1404_1_377 ec53995_1404_1_321 ec53995_1404_1_325 Bool.true Bool.false (ec53995_1404_1_384 ec53995_1404_1_307 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_377 ec53995_1404_1_102 ec53995_1404_1_60 ec53995_1404_1_176 ec53995_1404_1_227 (ec53995_1404_1_383 ec53995_1404_1_57 ec53995_1404_1_122 (nat_lit 20493) (ec53995_1404_1_376 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_1404_1_544)) (ec53995_1404_1_382 ec53995_1404_1_22 ec53995_1404_1_191 (nat_lit 12800) (ec53995_1404_1_378 ec53995_1404_1_40 ec53995_1404_1_22 ec53995_1404_1_252 ec53995_1404_1_380)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53995_1404_1_68 ec53995_1404_1_410 (Nat.add ec53995_1404_1_320 ec53995_1404_1_348) ec53995_1404_1_102 ec53995_1404_1_60 (Nat.mul (nat_lit 20493) ec53995_1404_1_117) (Nat.mul (nat_lit 12800) ec53995_1404_1_173) (ec53995_1404_1_461 ec53995_1404_1_57 ec53995_1404_1_117 (nat_lit 20493) (ec53995_1404_1_454 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_1404_1_560)) (ec53995_1404_1_459 ec53995_1404_1_22 ec53995_1404_1_173 (nat_lit 12800) (ec53995_1404_1_449 ec53995_1404_1_12 ec53995_1404_1_22 ec53995_1404_1_155 ec53995_1404_1_541)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1404_1_456 ec53995_1404_1_320 ec53995_1404_1_348 Bool.true Bool.false (ec53995_1404_1_462 ec53995_1404_1_303 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_456 ec53995_1404_1_92 ec53995_1404_1_276 ec53995_1404_1_151 ec53995_1404_1_229 (ec53995_1404_1_459 ec53995_1404_1_57 ec53995_1404_1_127 (nat_lit 69) (ec53995_1404_1_449 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_1404_1_560)) (ec53995_1404_1_461 ec53995_1404_1_260 ec53995_1404_1_187 (nat_lit 100) (ec53995_1404_1_454 ec53995_1404_1_33 ec53995_1404_1_260 ec53995_1404_1_255 ec53995_1404_1_458)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_1404_1_462 ec53995_1404_1_313 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_1404_1_456 ec53995_1404_1_271 ec53995_1404_1_51 ec53995_1404_1_216 ec53995_1404_1_204 (ec53995_1404_1_459 ec53995_1404_1_260 ec53995_1404_1_199 (nat_lit 594) (ec53995_1404_1_449 ec53995_1404_1_33 ec53995_1404_1_260 ec53995_1404_1_255 ec53995_1404_1_458)) (ec53995_1404_1_461 ec53995_1404_1_22 ec53995_1404_1_175 (nat_lit 256) (ec53995_1404_1_454 ec53995_1404_1_12 ec53995_1404_1_22 ec53995_1404_1_155 ec53995_1404_1_541)) ec53995_1404_1_185)))))) (ec53995_1404_1_384 ec53995_1404_1_300 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1404_1_377 ec53995_1404_1_54 ec53995_1404_1_24 ec53995_1404_1_228 ec53995_1404_1_159 (ec53995_1404_1_383 ec53995_1404_1_22 ec53995_1404_1_190 (nat_lit 6) (ec53995_1404_1_376 ec53995_1404_1_40 ec53995_1404_1_22 ec53995_1404_1_252 ec53995_1404_1_380)) (ec53995_1404_1_378 ec53995_1404_1_9 ec53995_1404_1_24 ec53995_1404_1_174 ec53995_1404_1_524) ec53995_1404_1_93)))))) (ec53995_1404_1_444 ec53995_1404_1_413 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1404_1_441 ec53995_1404_1_156 ec53995_1404_1_20 ec53995_1404_1_341 ec53995_1404_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53995_1404_1_441 ec53995_1404_1_53 ec53995_1404_1_24 ec53995_1404_1_224 ec53995_1404_1_218 (ec53995_1404_1_446 ec53995_1404_1_23 ec53995_1404_1_202 (nat_lit 6) (ec53995_1404_1_440 ec53995_1404_1_13 ec53995_1404_1_23 ec53995_1404_1_146 ec53995_1404_1_565)) (ec53995_1404_1_440 ec53995_1404_1_39 ec53995_1404_1_24 ec53995_1404_1_254 ec53995_1404_1_537)) (ec53995_1404_1_439 ec53995_1404_1_75 ec53995_1404_1_20 ec53995_1404_1_333 ec53995_1404_1_437) ec53995_1404_1_183)))

private theorem ec53995_1404_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_482 ec53995_1404_1_322) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_482 ec53995_1404_1_322 Bool.false Bool.true (ec53995_1404_1_572 p ec53995_1404_1_481 Bool.false (nat_lit 7349) (ec53995_1404_1_570 p ec53995_1404_1_271 ec53995_1404_1_51 ec53995_1404_1_338 ec53995_1404_1_356 (ec53995_1404_1_574 p ec53995_1404_1_260 ec53995_1404_1_317 (nat_lit 594) (ec53995_1404_1_620 p)) (ec53995_1404_1_571 p ec53995_1404_1_22 ec53995_1404_1_337 (nat_lit 256) (ec53995_1404_1_566 p ec53995_1404_1_113 ec53995_1404_1_22 ec53995_1404_1_466 (ec53995_1404_1_614 p))) ec53995_1404_1_185)) (ec53995_1404_1_572 p ec53995_1404_1_301 Bool.true (nat_lit 4279862) (ec53995_1404_1_573 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_57 (nat_lit 0) ec53995_1404_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1404_1_567 p)) (ec53995_1404_1_566 p ec53995_1404_1_7 ec53995_1404_1_57 ec53995_1404_1_125 (ec53995_1404_1_624 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_1404_1_629 :
    @LT.lt Real Real.instLT ec53995_1404_1_94 ec53995_1404_1_59 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53995_1404_1_128 ec53995_1404_1_387 (Nat.add ec53995_1404_1_346 ec53995_1404_1_504) ec53995_1404_1_94 ec53995_1404_1_59 (Nat.mul (nat_lit 3519) ec53995_1404_1_145) (Nat.mul (nat_lit 256) ec53995_1404_1_238) (ec53995_1404_1_447 ec53995_1404_1_57 ec53995_1404_1_145 (nat_lit 3519) (ec53995_1404_1_439 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_1404_1_590)) (ec53995_1404_1_446 ec53995_1404_1_20 ec53995_1404_1_238 (nat_lit 256) (ec53995_1404_1_440 ec53995_1404_1_75 ec53995_1404_1_20 ec53995_1404_1_333 ec53995_1404_1_437)) (nat_lit 2499) ((by decide +kernel)) ec53995_1404_1_627

private theorem ec53995_1404_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.add ec53995_1404_1_488 ec53995_1404_1_419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_582 p ec53995_1404_1_488 ec53995_1404_1_419 Bool.false Bool.false (ec53995_1404_1_580 p ec53995_1404_1_483 Bool.false (nat_lit 1919) (ec53995_1404_1_584 p (ec53995_1404_1_89 p) (ec53995_1404_1_43 p) ec53995_1404_1_369 ec53995_1404_1_329 (ec53995_1404_1_577 p ec53995_1404_1_234 (ec53995_1404_1_89 p) (ec53995_1404_1_551 p) (ec53995_1404_1_579 p)) (ec53995_1404_1_578 p ec53995_1404_1_160 (ec53995_1404_1_43 p) (ec53995_1404_1_534 p) (ec53995_1404_1_611 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1404_1_43 p)).2)) (ec53995_1404_1_580 p ec53995_1404_1_407 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1404_1_576 p) (ec53995_1404_1_262 p) (ec53995_1404_1_285 p) ec53995_1404_1_287 ec53995_1404_1_258 (ec53995_1404_1_577 p ec53995_1404_1_34 (ec53995_1404_1_262 p) (ec53995_1404_1_385 p) (ec53995_1404_1_618 p)) (ec53995_1404_1_578 p (nat_lit 1) (ec53995_1404_1_285 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838233536)) (ec53995_1404_1_626 p)) (ec53995_1404_1_268 p).2))

private theorem ec53995_1404_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) ec53995_1404_1_556 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_519 ec53995_1404_1_556) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_519 ec53995_1404_1_556 Bool.true Bool.true (ec53995_1404_1_628 p)

private theorem ec53995_1404_1_632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_396 (Nat.add ec53995_1404_1_172 ec53995_1404_1_221) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_396 ec53995_1404_1_94 ec53995_1404_1_59 ec53995_1404_1_172 ec53995_1404_1_221 (ec53995_1404_1_408 ec53995_1404_1_57 ec53995_1404_1_130 (nat_lit 3519) (ec53995_1404_1_404 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_1404_1_550)) (ec53995_1404_1_409 ec53995_1404_1_20 ec53995_1404_1_201 (nat_lit 256) (ec53995_1404_1_394 ec53995_1404_1_27 ec53995_1404_1_20 ec53995_1404_1_296 ec53995_1404_1_399)) ec53995_1404_1_629

private theorem ec53995_1404_1_633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_396 ec53995_1404_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_396 (Nat.add ec53995_1404_1_298 ec53995_1404_1_311) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1404_1_396 ec53995_1404_1_298 ec53995_1404_1_311 Bool.true Bool.false ec53995_1404_1_632

private theorem ec53995_1404_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1404_1_396 (Nat.add ec53995_1404_1_298 ec53995_1404_1_311) (Bool.or Bool.true Bool.false) :=
  ec53995_1404_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1404_1_396 ec53995_1404_1_283 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1404_1_396 ec53995_1404_1_20 ec53995_1404_1_141 ec53995_1404_1_189 ec53995_1404_1_158 (ec53995_1404_1_404 ec53995_1404_1_27 ec53995_1404_1_20 ec53995_1404_1_296 ec53995_1404_1_399) (ec53995_1404_1_394 ec53995_1404_1_10 ec53995_1404_1_141 ec53995_1404_1_150 ec53995_1404_1_531) ec53995_1404_1_249))

private theorem ec53995_1404_1_635 :
    @LT.lt Real Real.instLT ec53995_1404_1_94 ec53995_1404_1_180 :=
  ec53995_1404_1_119 ec53995_1404_1_368 ec53995_1404_1_443 ec53995_1404_1_94 ec53995_1404_1_180 ec53995_1404_1_149 ec53995_1404_1_196 (ec53995_1404_1_409 ec53995_1404_1_57 ec53995_1404_1_118 (nat_lit 3519) (ec53995_1404_1_394 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_1404_1_550)) (ec53995_1404_1_408 ec53995_1404_1_141 ec53995_1404_1_148 (nat_lit 256) (ec53995_1404_1_404 ec53995_1404_1_10 ec53995_1404_1_141 ec53995_1404_1_150 ec53995_1404_1_531)) (nat_lit 0) ((by decide +kernel)) ec53995_1404_1_634

private theorem ec53995_1404_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_417 p) (Nat.add ec53995_1404_1_172 ec53995_1404_1_198) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_417 p) ec53995_1404_1_94 ec53995_1404_1_180 ec53995_1404_1_172 ec53995_1404_1_198 (ec53995_1404_1_421 p ec53995_1404_1_57 ec53995_1404_1_130 (nat_lit 3519) (ec53995_1404_1_418 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1404_1_552 p))) (ec53995_1404_1_420 p ec53995_1404_1_141 ec53995_1404_1_158 (nat_lit 256) (ec53995_1404_1_412 p ec53995_1404_1_10 ec53995_1404_1_141 ec53995_1404_1_150 (ec53995_1404_1_533 p))) ec53995_1404_1_635

private theorem ec53995_1404_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_417 p) ec53995_1404_1_310 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_417 p) (Nat.add ec53995_1404_1_286 ec53995_1404_1_310) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_417 p) ec53995_1404_1_286 ec53995_1404_1_310 Bool.true Bool.false (ec53995_1404_1_636 p)

private theorem ec53995_1404_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_448 ec53995_1404_1_478) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_448 ec53995_1404_1_478 Bool.false Bool.false (ec53995_1404_1_572 p ec53995_1404_1_429 Bool.false (nat_lit 1881599) (ec53995_1404_1_568 p ec53995_1404_1_260 ec53995_1404_1_23 ec53995_1404_1_317 ec53995_1404_1_267 (ec53995_1404_1_620 p) (ec53995_1404_1_566 p (nat_lit 1) ec53995_1404_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63485452)) (ec53995_1404_1_625 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1404_1_572 p ec53995_1404_1_467 Bool.false (nat_lit 313599) (ec53995_1404_1_568 p ec53995_1404_1_54 ec53995_1404_1_24 ec53995_1404_1_353 ec53995_1404_1_304 (ec53995_1404_1_574 p ec53995_1404_1_22 ec53995_1404_1_342 (nat_lit 6) (ec53995_1404_1_562 p ec53995_1404_1_113 ec53995_1404_1_22 ec53995_1404_1_466 (ec53995_1404_1_614 p))) (ec53995_1404_1_566 p ec53995_1404_1_42 ec53995_1404_1_24 ec53995_1404_1_250 (ec53995_1404_1_619 p)) ec53995_1404_1_93))

private theorem ec53995_1404_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_417 p) (Nat.add ec53995_1404_1_286 ec53995_1404_1_310) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_637 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_417 p) ec53995_1404_1_291 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1404_1_417 p) ec53995_1404_1_141 (ec53995_1404_1_76 p) ec53995_1404_1_148 ec53995_1404_1_201 (ec53995_1404_1_418 p ec53995_1404_1_10 ec53995_1404_1_141 ec53995_1404_1_150 (ec53995_1404_1_533 p)) (ec53995_1404_1_412 p ec53995_1404_1_27 (ec53995_1404_1_76 p) ec53995_1404_1_296 (ec53995_1404_1_414 p)) (ec53995_1404_1_603 p)))

private theorem ec53995_1404_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1404_1_94 (ec53995_1404_1_129 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_119 (ec53995_1404_1_375 p) (Nat.add ec53995_1404_1_286 ec53995_1404_1_310) ec53995_1404_1_94 (ec53995_1404_1_129 p) ec53995_1404_1_149 (Nat.mul (nat_lit 256) ec53995_1404_1_189) (ec53995_1404_1_420 p ec53995_1404_1_57 ec53995_1404_1_118 (nat_lit 3519) (ec53995_1404_1_412 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1404_1_552 p))) (ec53995_1404_1_421 p (ec53995_1404_1_76 p) ec53995_1404_1_189 (nat_lit 256) (ec53995_1404_1_418 p ec53995_1404_1_27 (ec53995_1404_1_76 p) ec53995_1404_1_296 (ec53995_1404_1_414 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_1404_1_639 p)

private theorem ec53995_1404_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_469 ec53995_1404_1_539) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_469 ec53995_1404_1_539 Bool.true Bool.false (ec53995_1404_1_572 p ec53995_1404_1_465 Bool.true (nat_lit 62026) (ec53995_1404_1_573 p ec53995_1404_1_92 ec53995_1404_1_276 ec53995_1404_1_302 ec53995_1404_1_336 (ec53995_1404_1_574 p ec53995_1404_1_57 ec53995_1404_1_294 (nat_lit 69) (ec53995_1404_1_562 p ec53995_1404_1_7 ec53995_1404_1_57 ec53995_1404_1_125 (ec53995_1404_1_624 p))) (ec53995_1404_1_589 p (nat_lit 100) (ec53995_1404_1_621 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_1404_1_569 p ec53995_1404_1_493 ec53995_1404_1_500 Bool.false Bool.false (ec53995_1404_1_572 p ec53995_1404_1_487 Bool.false (nat_lit 6399) (ec53995_1404_1_568 p (ec53995_1404_1_138 p) (ec53995_1404_1_279 p) ec53995_1404_1_362 ec53995_1404_1_361 (ec53995_1404_1_574 p (ec53995_1404_1_78 p) ec53995_1404_1_351 (nat_lit 50) (ec53995_1404_1_562 p ec53995_1404_1_165 (ec53995_1404_1_78 p) ec53995_1404_1_494 (ec53995_1404_1_612 p))) (ec53995_1404_1_566 p ec53995_1404_1_186 (ec53995_1404_1_279 p) (ec53995_1404_1_508 p) (ec53995_1404_1_610 p)) (ec53995_1404_1_233 p))) (ec53995_1404_1_572 p ec53995_1404_1_498 Bool.false (nat_lit 313599) (ec53995_1404_1_568 p ec53995_1404_1_20 ec53995_1404_1_141 ec53995_1404_1_386 ec53995_1404_1_367 (ec53995_1404_1_562 p ec53995_1404_1_247 ec53995_1404_1_20 (ec53995_1404_1_548 p) (ec53995_1404_1_564 p)) (ec53995_1404_1_566 p ec53995_1404_1_215 ec53995_1404_1_141 (ec53995_1404_1_532 p) (ec53995_1404_1_607 p)) ec53995_1404_1_249)))

private theorem ec53995_1404_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_403 p) (Nat.add ec53995_1404_1_172 ec53995_1404_1_221) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_403 p) ec53995_1404_1_94 (ec53995_1404_1_129 p) ec53995_1404_1_172 ec53995_1404_1_221 (ec53995_1404_1_405 p ec53995_1404_1_57 ec53995_1404_1_130 (nat_lit 3519) (ec53995_1404_1_397 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1404_1_549 p))) (ec53995_1404_1_406 p (ec53995_1404_1_76 p) ec53995_1404_1_201 (nat_lit 256) (ec53995_1404_1_398 p ec53995_1404_1_27 (ec53995_1404_1_76 p) (ec53995_1404_1_273 p) (ec53995_1404_1_400 p))) (ec53995_1404_1_640 p)

private theorem ec53995_1404_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_403 p) ec53995_1404_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_403 p) (Nat.add ec53995_1404_1_298 ec53995_1404_1_311) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_403 p) ec53995_1404_1_298 ec53995_1404_1_311 Bool.true Bool.false (ec53995_1404_1_642 p)

private theorem ec53995_1404_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_403 p) (Nat.add ec53995_1404_1_298 ec53995_1404_1_311) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_643 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1404_1_403 p) ec53995_1404_1_283 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1404_1_403 p) (ec53995_1404_1_76 p) (ec53995_1404_1_78 p) ec53995_1404_1_189 ec53995_1404_1_158 (ec53995_1404_1_397 p ec53995_1404_1_27 (ec53995_1404_1_76 p) (ec53995_1404_1_273 p) (ec53995_1404_1_400 p)) (ec53995_1404_1_398 p ec53995_1404_1_10 (ec53995_1404_1_78 p) ec53995_1404_1_150 (ec53995_1404_1_530 p)) (ec53995_1404_1_605 p)))

private theorem ec53995_1404_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1404_1_94 (ec53995_1404_1_120 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_119 (ec53995_1404_1_372 p) ec53995_1404_1_443 ec53995_1404_1_94 (ec53995_1404_1_120 p) ec53995_1404_1_149 ec53995_1404_1_196 (ec53995_1404_1_406 p ec53995_1404_1_57 ec53995_1404_1_118 (nat_lit 3519) (ec53995_1404_1_398 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1404_1_549 p))) (ec53995_1404_1_405 p (ec53995_1404_1_78 p) ec53995_1404_1_148 (nat_lit 256) (ec53995_1404_1_397 p ec53995_1404_1_10 (ec53995_1404_1_78 p) ec53995_1404_1_150 (ec53995_1404_1_530 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_1404_1_644 p)

private theorem ec53995_1404_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) (Nat.add ec53995_1404_1_161 ec53995_1404_1_212) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_472 p) ec53995_1404_1_94 (ec53995_1404_1_120 p) ec53995_1404_1_161 ec53995_1404_1_212 (ec53995_1404_1_476 p ec53995_1404_1_57 ec53995_1404_1_108 (nat_lit 3519) (ec53995_1404_1_474 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_1404_1_587 p))) (ec53995_1404_1_479 p (ec53995_1404_1_78 p) ec53995_1404_1_171 (nat_lit 256) (ec53995_1404_1_473 p ec53995_1404_1_17 (ec53995_1404_1_78 p) ec53995_1404_1_152 (ec53995_1404_1_545 p))) (ec53995_1404_1_645 p)

private theorem ec53995_1404_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_1404_1_282) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_477 p ec53995_1404_1_282 Bool.true (nat_lit 49) (ec53995_1404_1_646 p)

private theorem ec53995_1404_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) ec53995_1404_1_323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) (Nat.add ec53995_1404_1_309 ec53995_1404_1_323) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1404_1_472 p) ec53995_1404_1_309 ec53995_1404_1_323 Bool.true Bool.false (ec53995_1404_1_647 p)

private theorem ec53995_1404_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_472 p) (Nat.add ec53995_1404_1_309 ec53995_1404_1_323) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_648 p (ec53995_1404_1_477 p ec53995_1404_1_299 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1404_1_472 p) (ec53995_1404_1_138 p) (ec53995_1404_1_279 p) ec53995_1404_1_211 ec53995_1404_1_188 (ec53995_1404_1_476 p (ec53995_1404_1_78 p) ec53995_1404_1_169 (nat_lit 50) (ec53995_1404_1_474 p ec53995_1404_1_17 (ec53995_1404_1_78 p) ec53995_1404_1_152 (ec53995_1404_1_545 p))) (ec53995_1404_1_473 p ec53995_1404_1_32 (ec53995_1404_1_279 p) (ec53995_1404_1_270 p) (ec53995_1404_1_475 p)) (ec53995_1404_1_233 p)))

private theorem ec53995_1404_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1404_1_86 (ec53995_1404_1_297 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 756024) ec53995_1404_1_70 (ec53995_1404_1_434 p) (Nat.add ec53995_1404_1_309 ec53995_1404_1_323) ec53995_1404_1_86 (ec53995_1404_1_297 p) (Nat.mul (nat_lit 87975) ec53995_1404_1_133) (Nat.mul (nat_lit 128) ec53995_1404_1_195) (ec53995_1404_1_479 p ec53995_1404_1_57 ec53995_1404_1_133 (nat_lit 87975) (ec53995_1404_1_473 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_1404_1_587 p))) (ec53995_1404_1_476 p (ec53995_1404_1_279 p) ec53995_1404_1_195 (nat_lit 128) (ec53995_1404_1_474 p ec53995_1404_1_32 (ec53995_1404_1_279 p) (ec53995_1404_1_270 p) (ec53995_1404_1_475 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_1404_1_649 p)

private theorem ec53995_1404_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.add ec53995_1404_1_200 ec53995_1404_1_246) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_515 p ec53995_1404_1_86 (ec53995_1404_1_297 p) ec53995_1404_1_200 ec53995_1404_1_246 (ec53995_1404_1_512 p ec53995_1404_1_57 ec53995_1404_1_167 (nat_lit 87975) (ec53995_1404_1_510 p (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3856920)) (ec53995_1404_1_596 p))) (ec53995_1404_1_514 p (ec53995_1404_1_279 p) ec53995_1404_1_236 (nat_lit 128) (ec53995_1404_1_506 p ec53995_1404_1_73 (ec53995_1404_1_279 p) ec53995_1404_1_423 (ec53995_1404_1_509 p))) (ec53995_1404_1_650 p)

private theorem ec53995_1404_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.mul (Nat.succ (nat_lit 9)) ec53995_1404_1_352) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_513 p ec53995_1404_1_352 Bool.true (nat_lit 9) (ec53995_1404_1_651 p)

private theorem ec53995_1404_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_517 ec53995_1404_1_527) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_517 ec53995_1404_1_527 Bool.false Bool.false (ec53995_1404_1_572 p ec53995_1404_1_505 Bool.false (nat_lit 313599) (ec53995_1404_1_568 p ec53995_1404_1_156 ec53995_1404_1_20 ec53995_1404_1_431 ec53995_1404_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1404_1_567 p) ec53995_1404_1_53 ec53995_1404_1_24 ec53995_1404_1_290 ec53995_1404_1_305 (ec53995_1404_1_574 p ec53995_1404_1_23 ec53995_1404_1_272 (nat_lit 6) (ec53995_1404_1_562 p (nat_lit 1) ec53995_1404_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63485452)) (ec53995_1404_1_625 p))) (ec53995_1404_1_562 p ec53995_1404_1_42 ec53995_1404_1_24 ec53995_1404_1_250 (ec53995_1404_1_619 p))) (ec53995_1404_1_566 p ec53995_1404_1_247 ec53995_1404_1_20 (ec53995_1404_1_548 p) (ec53995_1404_1_564 p)) ec53995_1404_1_183)) (ec53995_1404_1_638 p)

private theorem ec53995_1404_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) ec53995_1404_1_232 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.add ec53995_1404_1_365 ec53995_1404_1_232) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_516 p ec53995_1404_1_365 ec53995_1404_1_232 Bool.true Bool.true (ec53995_1404_1_652 p)

private theorem ec53995_1404_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) ec53995_1404_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_555 ec53995_1404_1_586) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_555 ec53995_1404_1_586 Bool.false Bool.false (ec53995_1404_1_653 p)

private theorem ec53995_1404_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.add ec53995_1404_1_365 ec53995_1404_1_232) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_654 p (ec53995_1404_1_513 p ec53995_1404_1_193 Bool.true (nat_lit 822405) (ec53995_1404_1_515 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_57 (nat_lit 0) ec53995_1404_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1404_1_511 p)) (ec53995_1404_1_598 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_1404_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_519 ec53995_1404_1_556) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_631 p (ec53995_1404_1_641 p)

private theorem ec53995_1404_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_511 p) (Nat.add ec53995_1404_1_433 ec53995_1404_1_427) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_516 p ec53995_1404_1_433 ec53995_1404_1_427 Bool.true Bool.true (ec53995_1404_1_516 p ec53995_1404_1_242 ec53995_1404_1_359 Bool.false Bool.true (ec53995_1404_1_513 p ec53995_1404_1_225 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1404_1_511 p) ec53995_1404_1_88 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_210 (nat_lit 0) (ec53995_1404_1_510 p ec53995_1404_1_2 ec53995_1404_1_88 ec53995_1404_1_168 (ec53995_1404_1_594 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_1404_1_511 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53995_1404_1_88 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec53995_1404_1_513 p ec53995_1404_1_330 Bool.true (nat_lit 8191) (ec53995_1404_1_515 p ec53995_1404_1_264 ec53995_1404_1_101 ec53995_1404_1_237 ec53995_1404_1_208 (ec53995_1404_1_512 p ec53995_1404_1_260 ec53995_1404_1_217 (nat_lit 10) (ec53995_1404_1_510 p ec53995_1404_1_38 ec53995_1404_1_260 ec53995_1404_1_281 (ec53995_1404_1_588 p))) (ec53995_1404_1_514 p ec53995_1404_1_57 ec53995_1404_1_147 (nat_lit 7) (ec53995_1404_1_598 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53995_1404_1_41 ec53995_1404_1_371 (Nat.add ec53995_1404_1_162 ec53995_1404_1_116) ec53995_1404_1_264 ec53995_1404_1_101 (Nat.mul (nat_lit 10) ec53995_1404_1_135) (Nat.mul (nat_lit 7) ec53995_1404_1_66) (ec53995_1404_1_392 ec53995_1404_1_260 ec53995_1404_1_135 (nat_lit 10) (ec53995_1404_1_388 ec53995_1404_1_11 ec53995_1404_1_260 ec53995_1404_1_164 ec53995_1404_1_389)) (ec53995_1404_1_393 ec53995_1404_1_57 ec53995_1404_1_66 (nat_lit 7) (ec53995_1404_1_390 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_1404_1_528)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1404_1_391 ec53995_1404_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_1404_1_57) ec53995_1404_1_162 ec53995_1404_1_116 (ec53995_1404_1_393 ec53995_1404_1_260 ec53995_1404_1_112 (nat_lit 100) (ec53995_1404_1_390 ec53995_1404_1_11 ec53995_1404_1_260 ec53995_1404_1_164 ec53995_1404_1_389)) (ec53995_1404_1_392 ec53995_1404_1_57 ec53995_1404_1_71 (nat_lit 70) (ec53995_1404_1_388 (nat_lit 1) ec53995_1404_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_1404_1_528)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec53995_1404_1_656 p)

private theorem ec53995_1404_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) ec53995_1404_1_595 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_567 p) (Nat.add ec53995_1404_1_591 ec53995_1404_1_595) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_569 p ec53995_1404_1_591 ec53995_1404_1_595 Bool.true Bool.false (ec53995_1404_1_657 p)

private theorem ec53995_1404_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1404_1_349 (ec53995_1404_1_279 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3856920) ec53995_1404_1_137 (ec53995_1404_1_503 p) (Nat.add ec53995_1404_1_433 ec53995_1404_1_427) ec53995_1404_1_349 (ec53995_1404_1_279 p) (Nat.add ec53995_1404_1_203 ec53995_1404_1_240) (ec53995_1404_1_143 ec53995_1404_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1404_1_511 p) ec53995_1404_1_88 ec53995_1404_1_266 ec53995_1404_1_203 ec53995_1404_1_240 (ec53995_1404_1_506 p ec53995_1404_1_2 ec53995_1404_1_88 ec53995_1404_1_168 (ec53995_1404_1_594 p)) (ec53995_1404_1_514 p ec53995_1404_1_260 ec53995_1404_1_223 (nat_lit 64) (ec53995_1404_1_506 p ec53995_1404_1_38 ec53995_1404_1_260 ec53995_1404_1_281 (ec53995_1404_1_588 p)))) (ec53995_1404_1_510 p ec53995_1404_1_73 (ec53995_1404_1_279 p) ec53995_1404_1_423 (ec53995_1404_1_509 p)) (nat_lit 1279) ((by decide +kernel)) (ec53995_1404_1_658 p)

private theorem ec53995_1404_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1404_1_262 p) ec53995_1404_1_83 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1404_1_262 p) ec53995_1404_1_83) (ec53995_1404_1_279 p) ec53995_1404_1_349 (ec53995_1404_1_36 (nat_lit 64) (ec53995_1404_1_262 p) ec53995_1404_1_57 (ec53995_1404_1_606 p)) (ec53995_1404_1_660 p)

private theorem ec53995_1404_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1404_1_83 (ec53995_1404_1_262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1404_1_262 p) ec53995_1404_1_83 (ec53995_1404_1_661 p)

private theorem ec53995_1404_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1404_1_576 p) (Nat.add ec53995_1404_1_293 ec53995_1404_1_289) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1404_1_581 p ec53995_1404_1_83 (ec53995_1404_1_262 p) ec53995_1404_1_293 ec53995_1404_1_289 (ec53995_1404_1_585 p ec53995_1404_1_57 ec53995_1404_1_269 (nat_lit 18446744073709551616) (ec53995_1404_1_577 p ec53995_1404_1_8 ec53995_1404_1_57 (ec53995_1404_1_324 p) (ec53995_1404_1_623 p))) (ec53995_1404_1_622 p) (ec53995_1404_1_662 p)

private theorem ec53995_1404_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p)) → @LT.lt Real Real.instLT (ec53995_1404_1_274 p) (ec53995_1404_1_345 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53995_1404_1_345 p) (ec53995_1404_1_274 p) h

private theorem ec53995_1404_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_214 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1404_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1404_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53995_1404_1_345 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53995_1404_1_288 p).2 ((ec53995_1404_1_154 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)).1 (ec53995_1404_1_609 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_274 p) (ec53995_1404_1_345 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_274 p) (ec53995_1404_1_278 p)) (ec53995_1404_1_664 p h)))

private theorem ec53995_1404_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 63485452) ec53995_1404_1_259 (ec53995_1404_1_554 p) (Nat.add ec53995_1404_1_591 ec53995_1404_1_595) (ec53995_1404_1_659 p (ec53995_1404_1_655 p (ec53995_1404_1_569 p ec53995_1404_1_499 ec53995_1404_1_547 Bool.false Bool.false (ec53995_1404_1_572 p ec53995_1404_1_497 Bool.false (nat_lit 313599) (ec53995_1404_1_570 p ec53995_1404_1_141 (ec53995_1404_1_76 p) ec53995_1404_1_366 ec53995_1404_1_373 (ec53995_1404_1_562 p ec53995_1404_1_215 ec53995_1404_1_141 (ec53995_1404_1_532 p) (ec53995_1404_1_607 p)) (ec53995_1404_1_566 p ec53995_1404_1_239 (ec53995_1404_1_76 p) (ec53995_1404_1_543 p) (ec53995_1404_1_599 p)) (ec53995_1404_1_603 p))) (ec53995_1404_1_569 p ec53995_1404_1_495 ec53995_1404_1_523 Bool.false Bool.false (ec53995_1404_1_572 p ec53995_1404_1_489 Bool.false (nat_lit 313599) (ec53995_1404_1_570 p (ec53995_1404_1_76 p) (ec53995_1404_1_78 p) ec53995_1404_1_374 ec53995_1404_1_350 (ec53995_1404_1_562 p ec53995_1404_1_239 (ec53995_1404_1_76 p) (ec53995_1404_1_543 p) (ec53995_1404_1_599 p)) (ec53995_1404_1_615 p) (ec53995_1404_1_605 p))) (ec53995_1404_1_572 p ec53995_1404_1_520 Bool.false (nat_lit 6399) (ec53995_1404_1_570 p (ec53995_1404_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1404_1_78 p) ec53995_1404_1_265) ec53995_1404_1_360 ec53995_1404_1_480 (ec53995_1404_1_562 p ec53995_1404_1_186 (ec53995_1404_1_279 p) (ec53995_1404_1_508 p) (ec53995_1404_1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1404_1_567 p) (ec53995_1404_1_78 p) ec53995_1404_1_265 ec53995_1404_1_350 ec53995_1404_1_335 (ec53995_1404_1_615 p) (ec53995_1404_1_589 p (nat_lit 7) (ec53995_1404_1_621 p))) (ec53995_1404_1_36 (nat_lit 7) (ec53995_1404_1_262 p) (ec53995_1404_1_43 p) (ec53995_1404_1_606 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73786976294838233536) ec53995_1404_1_245 (ec53995_1404_1_557 p) (Nat.add ec53995_1404_1_558 ec53995_1404_1_592) (ec53995_1404_1_262 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53995_1404_1_43 p)) ec53995_1404_1_289 (Nat.mul (nat_lit 128) ec53995_1404_1_340) (ec53995_1404_1_622 p) (ec53995_1404_1_585 p (ec53995_1404_1_43 p) ec53995_1404_1_340 (nat_lit 128) (ec53995_1404_1_577 p ec53995_1404_1_160 (ec53995_1404_1_43 p) (ec53995_1404_1_534 p) (ec53995_1404_1_611 p))) (nat_lit 14) ((by decide +kernel)) Bool.true (ec53995_1404_1_582 p ec53995_1404_1_558 ec53995_1404_1_592 Bool.true Bool.true (ec53995_1404_1_582 p ec53995_1404_1_522 ec53995_1404_1_529 Bool.true Bool.false (ec53995_1404_1_582 p ec53995_1404_1_492 ec53995_1404_1_312 Bool.false Bool.true (ec53995_1404_1_580 p ec53995_1404_1_486 Bool.false (nat_lit 959) (ec53995_1404_1_583 p (ec53995_1404_1_64 p) (ec53995_1404_1_89 p) ec53995_1404_1_357 ec53995_1404_1_370 (ec53995_1404_1_577 p ec53995_1404_1_194 (ec53995_1404_1_64 p) (ec53995_1404_1_540 p) (ec53995_1404_1_608 p)) (ec53995_1404_1_600 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_1404_1_35 p) (ec53995_1404_1_55 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1404_1_35 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1404_1_35 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53995_1404_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1404_1_35 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1404_1_214 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53995_1404_1_182 p).1 (ec53995_1404_1_609 p)) (ec53995_1404_1_665 p h)))))) (ec53995_1404_1_580 p ec53995_1404_1_284 Bool.true (nat_lit 18446744073709551615) (ec53995_1404_1_581 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1404_1_57 (nat_lit 0) ec53995_1404_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1404_1_576 p)) (ec53995_1404_1_578 p ec53995_1404_1_8 ec53995_1404_1_57 (ec53995_1404_1_324 p) (ec53995_1404_1_623 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53995_1404_1_630 p)) (ec53995_1404_1_582 p ec53995_1404_1_526 ec53995_1404_1_559 Bool.true Bool.true (ec53995_1404_1_582 p ec53995_1404_1_468 ec53995_1404_1_425 Bool.false Bool.true (ec53995_1404_1_580 p ec53995_1404_1_464 Bool.false (nat_lit 15) (ec53995_1404_1_584 p (ec53995_1404_1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec53995_1404_1_231 p)) ec53995_1404_1_306 ec53995_1404_1_328 (ec53995_1404_1_577 p ec53995_1404_1_77 (ec53995_1404_1_354 p) (ec53995_1404_1_485 p) (ec53995_1404_1_616 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1404_1_576 p) (ec53995_1404_1_231 p) ec53995_1404_1_319 (nat_lit 60) (ec53995_1404_1_578 p ec53995_1404_1_111 (ec53995_1404_1_231 p) (ec53995_1404_1_525 p) (ec53995_1404_1_613 p))) (ec53995_1404_1_288 p).1)) (ec53995_1404_1_580 p ec53995_1404_1_416 Bool.true (nat_lit 15) (ec53995_1404_1_581 p (ec53995_1404_1_285 p) (ec53995_1404_1_354 p) ec53995_1404_1_257 ec53995_1404_1_308 (ec53995_1404_1_577 p (nat_lit 1) (ec53995_1404_1_285 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838233536)) (ec53995_1404_1_626 p)) (ec53995_1404_1_578 p ec53995_1404_1_77 (ec53995_1404_1_354 p) (ec53995_1404_1_485 p) (ec53995_1404_1_616 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53995_1404_1_274 p) (ec53995_1404_1_345 p) (ec53995_1404_1_664 p h) (ec53995_1404_1_278 p))))) (ec53995_1404_1_582 p ec53995_1404_1_496 ec53995_1404_1_538 Bool.false Bool.true (ec53995_1404_1_580 p ec53995_1404_1_490 Bool.false (nat_lit 959) (ec53995_1404_1_583 p (ec53995_1404_1_21 p) (ec53995_1404_1_89 p) ec53995_1404_1_363 ec53995_1404_1_370 (ec53995_1404_1_577 p ec53995_1404_1_219 (ec53995_1404_1_21 p) (ec53995_1404_1_546 p) (ec53995_1404_1_601 p)) (ec53995_1404_1_600 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec53995_1404_1_55 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_326 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec53995_1404_1_26 (ec53995_1404_1_401 p) ec53995_1404_1_347 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_326 p) (nat_lit 0) ec53995_1404_1_134 (ec53995_1404_1_435 p) (ec53995_1404_1_536 p) (nat_lit 0) ((by decide +kernel)) (ec53995_1404_1_502 p Bool.true Bool.false (ec53995_1404_1_470 p Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1404_1_426 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1404_1_30 p) (nat_lit 0) ec53995_1404_1_62 (ec53995_1404_1_436 p) (ec53995_1404_1_553 p) (ec53995_1404_1_604 p))) (ec53995_1404_1_597 p))) (ec53995_1404_1_25 p))))) (ec53995_1404_1_582 p ec53995_1404_1_521 ec53995_1404_1_422 Bool.false Bool.true (ec53995_1404_1_580 p ec53995_1404_1_518 Bool.false (nat_lit 959) (ec53995_1404_1_584 p (ec53995_1404_1_231 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1404_1_64 p) (ec53995_1404_1_21 p)) ec53995_1404_1_315 ec53995_1404_1_484 (ec53995_1404_1_577 p ec53995_1404_1_111 (ec53995_1404_1_231 p) (ec53995_1404_1_525 p) (ec53995_1404_1_613 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1404_1_576 p) (ec53995_1404_1_64 p) (ec53995_1404_1_21 p) ec53995_1404_1_355 ec53995_1404_1_364 (ec53995_1404_1_578 p ec53995_1404_1_194 (ec53995_1404_1_64 p) (ec53995_1404_1_540 p) (ec53995_1404_1_608 p)) (ec53995_1404_1_578 p ec53995_1404_1_219 (ec53995_1404_1_21 p) (ec53995_1404_1_546 p) (ec53995_1404_1_601 p))) ((ec53995_1404_1_182 p).2.2.2.2.1 (ec53995_1404_1_665 p h)))) (ec53995_1404_1_663 p))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem walls_le_Q : p.Z ≤ Q p := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53995_1404_1_345 p) (ec53995_1404_1_274 p)) (ec53995_1404_1_666 p))

theorem overhead_nonneg : 0 ≤ overhead p := by unfold overhead; positivity

private theorem ec53995_1717_1_15 :
    ∀ (sy : Bool) (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn sy y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false

private theorem ec53995_1717_1_43 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53995_1717_1_15 Bool.false (nat_lit 0)

private theorem ec53995_1717_1_82 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) n)) (@LT.lt Real Real.instLT (ec53995_1717_1_52 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53995_1717_1_52 p)

private theorem ec53995_1717_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_1717_1_56) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_1717_1_56 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_1717_1_56

private theorem ec53995_1717_1_93 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LE.le Real Real.instLE (ec53995_1717_1_52 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_1717_1_52 p)

private theorem ec53995_1717_1_121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_1717_1_129 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_1717_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1717_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53995_1717_1_100

private theorem ec53995_1717_1_169 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1717_1_100), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 s ec53995_1717_1_100 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53995_1717_1_100

private theorem ec53995_1717_1_170 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1717_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53995_1717_1_100

private theorem ec53995_1717_1_185 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1717_1_100) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53995_1717_1_100 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53995_1717_1_100

private theorem ec53995_1717_1_189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_1717_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53995_1717_1_100

private theorem ec53995_1717_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_1717_1_56) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_1717_1_56 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_1717_1_264 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_1717_1_265 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_1717_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_41)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1717_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LE.le Real Real.instLE (ec53995_1717_1_52 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_41) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_93 p ec53995_1717_1_41 ((by decide +kernel))).2

private theorem ec53995_1717_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1717_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_1717_1_52 p) → @LE.le Real Real.instLE (ec53995_1717_1_52 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_93 p ec53995_1717_1_58 ((by decide +kernel))).2

private theorem ec53995_1717_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1717_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_339 p).2.1

private theorem ec53995_1717_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1717_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_93 p ec53995_1717_1_57 ((by decide +kernel))).2.2.1

private theorem ec53995_1717_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_1717_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_338 p).2.1

private theorem ec53995_1717_1_379 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_1717_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_1717_1_130 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_1717_1_83

private theorem ec53995_1717_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Neg.neg Real Real.instNeg (ec53995_1717_1_405 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_1717_1_405 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53995_1717_1_405 p)

private theorem ec53995_1717_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1717_1_404 p))) (ec53995_1717_1_404 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1717_1_404 p)).2

private theorem ec53995_1717_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1717_1_406 p))) (ec53995_1717_1_406 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1717_1_406 p)).2

private theorem ec53995_1717_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg Real Real.instNeg (ec53995_1717_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_405 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec53995_1717_1_405 p)

private theorem ec53995_1717_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53995_1717_1_410 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_410 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53995_1717_1_410 p)).1

private theorem ec53995_1717_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_1717_1_453 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1717_1_453 p))) (ec53995_1717_1_453 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_1717_1_453 p)

private theorem ec53995_1717_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_1717_1_453 p))) (ec53995_1717_1_453 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_469 p).2

private theorem ec53995_1717_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_1717_1_453 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_469 p).1

private theorem ec53995_1717_1_537 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439

private theorem ec53995_1717_1_543 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439

private theorem ec53995_1717_1_551 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439 ec53995_1717_1_60 ec53995_1717_1_439 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439

private theorem ec53995_1717_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_1717_1_478 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_1717_1_478 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_1717_1_478 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_43 (nat_lit 1) (ec53995_1717_1_478 p)

private theorem ec53995_1717_1_644 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553

private theorem ec53995_1717_1_646 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 ec53995_1717_1_104 ec53995_1717_1_553 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553

private theorem ec53995_1717_1_648 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553

private theorem ec53995_1717_1_649 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553

private theorem ec53995_1717_1_655 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_645 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1717_1_645

private theorem ec53995_1717_1_656 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_645

private theorem ec53995_1717_1_668 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_645 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_645 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1717_1_645

private theorem ec53995_1717_1_684 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609

private theorem ec53995_1717_1_685 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609 ec53995_1717_1_66 ec53995_1717_1_609 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609

private theorem ec53995_1717_1_687 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609

private theorem ec53995_1717_1_693 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_689

private theorem ec53995_1717_1_696 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_689 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1717_1_689

private theorem ec53995_1717_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_100 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_189 (ec53995_1717_1_626 p)

private theorem ec53995_1717_1_704 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_100 d) :=
  ec53995_1717_1_170 ec53995_1717_1_614

private theorem ec53995_1717_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) ec53995_1717_1_100 (ec53995_1717_1_626 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_169 (ec53995_1717_1_626 p)

private theorem ec53995_1717_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_161 (ec53995_1717_1_626 p)

private theorem ec53995_1717_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_100 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_170 (ec53995_1717_1_626 p)

private theorem ec53995_1717_1_710 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 ec53995_1717_1_100 ec53995_1717_1_614 :=
  ec53995_1717_1_169 ec53995_1717_1_614

private theorem ec53995_1717_1_711 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 d t :=
  ec53995_1717_1_161 ec53995_1717_1_614

private theorem ec53995_1717_1_712 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_100 d) :=
  ec53995_1717_1_189 ec53995_1717_1_614

private theorem ec53995_1717_1_714 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_705

private theorem ec53995_1717_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_707 p)

private theorem ec53995_1717_1_720 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_705 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1717_1_705

private theorem ec53995_1717_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_707 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_707 p)

private theorem ec53995_1717_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943940) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943940) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943940) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_69 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p)

private theorem ec53995_1717_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p) ec53995_1717_1_69 (ec53995_1717_1_669 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p)

private theorem ec53995_1717_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943940) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943940) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943940) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_69 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p)

private theorem ec53995_1717_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) ec53995_1717_1_100 (ec53995_1717_1_650 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_169 (ec53995_1717_1_650 p)

private theorem ec53995_1717_1_736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_161 (ec53995_1717_1_650 p)

private theorem ec53995_1717_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_100 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_170 (ec53995_1717_1_650 p)

private theorem ec53995_1717_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_100 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_189 (ec53995_1717_1_650 p)

private theorem ec53995_1717_1_743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_731 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_731 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_731 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_731 p)

private theorem ec53995_1717_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_738 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_738 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_738 p)

private theorem ec53995_1717_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_738 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_738 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_738 p)

private theorem ec53995_1717_1_767 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_191 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691

private theorem ec53995_1717_1_770 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_191 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691

private theorem ec53995_1717_1_771 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691

private theorem ec53995_1717_1_772 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 ec53995_1717_1_191 ec53995_1717_1_691 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691

private theorem ec53995_1717_1_773 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1717_1_768

private theorem ec53995_1717_1_774 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1717_1_768

private theorem ec53995_1717_1_775 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_768

private theorem ec53995_1717_1_776 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1717_1_768

private theorem ec53995_1717_1_778 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_768

private theorem ec53995_1717_1_780 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725

private theorem ec53995_1717_1_781 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726

private theorem ec53995_1717_1_783 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725

private theorem ec53995_1717_1_786 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726

private theorem ec53995_1717_1_787 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725

private theorem ec53995_1717_1_789 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 ec53995_1717_1_103 ec53995_1717_1_725 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725

private theorem ec53995_1717_1_791 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726

private theorem ec53995_1717_1_793 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 ec53995_1717_1_90 ec53995_1717_1_726 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726

private theorem ec53995_1717_1_794 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_779

private theorem ec53995_1717_1_795 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_779 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1717_1_779

private theorem ec53995_1717_1_796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_785 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_1717_1_785

private theorem ec53995_1717_1_798 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_785 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_785 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1717_1_785

private theorem ec53995_1717_1_799 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_785

private theorem ec53995_1717_1_813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 454024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 454024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 454024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p)

private theorem ec53995_1717_1_814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 454024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 454024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 454024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_98 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p)

private theorem ec53995_1717_1_816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 454024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 454024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 454024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_98 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p)

private theorem ec53995_1717_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_101 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p)

private theorem ec53995_1717_1_819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) ec53995_1717_1_101 (ec53995_1717_1_766 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p)

private theorem ec53995_1717_1_820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_101 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p)

private theorem ec53995_1717_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) ec53995_1717_1_98 (ec53995_1717_1_765 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p)

private theorem ec53995_1717_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 605024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 605024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 605024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p)

private theorem ec53995_1717_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_825 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_825 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_825 p)

private theorem ec53995_1717_1_828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_815 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_815 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_815 p)

private theorem ec53995_1717_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_815 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_815 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_815 p)

private theorem ec53995_1717_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_825 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_825 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_825 p)

private theorem ec53995_1717_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_815 p)

private theorem ec53995_1717_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_825 p)

private theorem ec53995_1717_1_859 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_79) ec53995_1717_1_252 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_1717_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_1717_1_79)) (Nat.mul n ec53995_1717_1_252) :=
  ec53995_1717_1_778 ec53995_1717_1_79 ec53995_1717_1_252

private theorem ec53995_1717_1_872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4620812416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4620812416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4620812416) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)

private theorem ec53995_1717_1_873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) ec53995_1717_1_102 (ec53995_1717_1_844 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)

private theorem ec53995_1717_1_874 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4620812416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4620812416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4620812416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)

private theorem ec53995_1717_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4620812416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4620812416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4620812416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)

private theorem ec53995_1717_1_877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p)

private theorem ec53995_1717_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) ec53995_1717_1_105 (ec53995_1717_1_851 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p)

private theorem ec53995_1717_1_879 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_871 p)

private theorem ec53995_1717_1_881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_871 p)

private theorem ec53995_1717_1_884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_871 p)

private theorem ec53995_1717_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_105 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p)

private theorem ec53995_1717_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139943944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139943944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139943944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_105 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p)

private theorem ec53995_1717_1_888 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_871 p)

private theorem ec53995_1717_1_899 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439 ec53995_1717_1_22 ec53995_1717_1_231 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439 ec53995_1717_1_22 ec53995_1717_1_130 ec53995_1717_1_231 ec53995_1717_1_551

private theorem ec53995_1717_1_917 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)

private theorem ec53995_1717_1_941 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) ec53995_1717_1_79 ec53995_1717_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_1717_1_79) (Nat.mul n ec53995_1717_1_148) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_888 p ec53995_1717_1_79 ec53995_1717_1_148

private theorem ec53995_1717_1_944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_172 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)

private theorem ec53995_1717_1_949 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) ec53995_1717_1_172 (ec53995_1717_1_905 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)

private theorem ec53995_1717_1_951 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_172 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)

private theorem ec53995_1717_1_952 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)

private theorem ec53995_1717_1_953 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_950 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_950 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_950 p)

private theorem ec53995_1717_1_954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_950 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_950 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_950 p)

private theorem ec53995_1717_1_955 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_950 p)

private theorem ec53995_1717_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_950 p)

private theorem ec53995_1717_1_957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_950 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_950 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_950 p)

private theorem ec53995_1717_1_967 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53995_1717_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec53995_1717_1_468 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_1717_1_640 p) (ec53995_1717_1_468 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_1717_1_79 (ec53995_1717_1_468 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec53995_1717_1_970 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 ec53995_1717_1_45 ec53995_1717_1_385 :=
  ec53995_1717_1_648 ec53995_1717_1_45 ec53995_1717_1_40 ec53995_1717_1_385 ec53995_1717_1_646

private theorem ec53995_1717_1_983 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609 ec53995_1717_1_35 ec53995_1717_1_208 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609 ec53995_1717_1_35 ec53995_1717_1_401 ec53995_1717_1_208 ec53995_1717_1_685

private theorem ec53995_1717_1_986 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 ec53995_1717_1_42 ec53995_1717_1_471 :=
  ec53995_1717_1_711 ec53995_1717_1_42 ec53995_1717_1_38 ec53995_1717_1_471 ec53995_1717_1_710

private theorem ec53995_1717_1_987 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) ec53995_1717_1_42 (ec53995_1717_1_411 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_708 p ec53995_1717_1_42 (ec53995_1717_1_96 p) (ec53995_1717_1_411 p) (ec53995_1717_1_706 p)

private theorem ec53995_1717_1_991 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p) ec53995_1717_1_33 ec53995_1717_1_240 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p) ec53995_1717_1_33 (ec53995_1717_1_453 p) ec53995_1717_1_240 (ec53995_1717_1_728 p)

private theorem ec53995_1717_1_992 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) ec53995_1717_1_42 ec53995_1717_1_471 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_736 p ec53995_1717_1_42 (ec53995_1717_1_96 p) ec53995_1717_1_471 (ec53995_1717_1_732 p)

private theorem ec53995_1717_1_999 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 ec53995_1717_1_94 ec53995_1717_1_549 :=
  ec53995_1717_1_771 ec53995_1717_1_94 ec53995_1717_1_38 ec53995_1717_1_549 ec53995_1717_1_772

private theorem ec53995_1717_1_1004 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 ec53995_1717_1_65 ec53995_1717_1_386 :=
  ec53995_1717_1_780 ec53995_1717_1_65 ec53995_1717_1_401 ec53995_1717_1_386 ec53995_1717_1_789

private theorem ec53995_1717_1_1005 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 ec53995_1717_1_47 ec53995_1717_1_382 :=
  ec53995_1717_1_786 ec53995_1717_1_47 ec53995_1717_1_401 ec53995_1717_1_382 ec53995_1717_1_793

private theorem ec53995_1717_1_1013 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 ec53995_1717_1_30 ec53995_1717_1_242 :=
  ec53995_1717_1_648 ec53995_1717_1_30 ec53995_1717_1_36 ec53995_1717_1_242 ec53995_1717_1_970

private theorem ec53995_1717_1_1019 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) ec53995_1717_1_54 (ec53995_1717_1_412 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_826 p ec53995_1717_1_54 (ec53995_1717_1_440 p) (ec53995_1717_1_412 p) (ec53995_1717_1_819 p)

private theorem ec53995_1717_1_1020 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) ec53995_1717_1_50 (ec53995_1717_1_407 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_813 p ec53995_1717_1_50 (ec53995_1717_1_437 p) (ec53995_1717_1_407 p) (ec53995_1717_1_824 p)

private theorem ec53995_1717_1_1034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_626 p) ec53995_1717_1_31 ec53995_1717_1_239 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_708 p ec53995_1717_1_31 (ec53995_1717_1_99 p) ec53995_1717_1_239 (ec53995_1717_1_987 p)

private theorem ec53995_1717_1_1035 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 ec53995_1717_1_614 ec53995_1717_1_31 ec53995_1717_1_239 :=
  ec53995_1717_1_711 ec53995_1717_1_31 ec53995_1717_1_200 ec53995_1717_1_239 ec53995_1717_1_986

private theorem ec53995_1717_1_1037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_1717_1_100 (ec53995_1717_1_650 p) ec53995_1717_1_31 ec53995_1717_1_239 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_736 p ec53995_1717_1_31 ec53995_1717_1_200 ec53995_1717_1_239 (ec53995_1717_1_992 p)

private theorem ec53995_1717_1_1039 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_279 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p)

private theorem ec53995_1717_1_1040 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) ec53995_1717_1_279 (ec53995_1717_1_1036 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p)

private theorem ec53995_1717_1_1041 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_279 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p)

private theorem ec53995_1717_1_1042 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p)

private theorem ec53995_1717_1_1044 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1043 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1043 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1043 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_1043 p)

private theorem ec53995_1717_1_1045 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1043 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1043 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1043 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1043 p)

private theorem ec53995_1717_1_1047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) ec53995_1717_1_67 (ec53995_1717_1_630 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_872 p ec53995_1717_1_67 (ec53995_1717_1_440 p) (ec53995_1717_1_630 p) (ec53995_1717_1_873 p)

private theorem ec53995_1717_1_1048 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) ec53995_1717_1_53 (ec53995_1717_1_670 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_877 p ec53995_1717_1_53 (ec53995_1717_1_405 p) (ec53995_1717_1_670 p) (ec53995_1717_1_878 p)

private theorem ec53995_1717_1_1052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 ec53995_1717_1_20 ec53995_1717_1_174 :=
  ec53995_1717_1_780 ec53995_1717_1_20 ec53995_1717_1_79 ec53995_1717_1_174 ec53995_1717_1_1004

private theorem ec53995_1717_1_1053 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 ec53995_1717_1_17 ec53995_1717_1_235 :=
  ec53995_1717_1_786 ec53995_1717_1_17 ec53995_1717_1_40 ec53995_1717_1_235 ec53995_1717_1_1005

private theorem ec53995_1717_1_1054 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 ec53995_1717_1_59 ec53995_1717_1_383 :=
  ec53995_1717_1_771 ec53995_1717_1_59 ec53995_1717_1_36 ec53995_1717_1_383 ec53995_1717_1_999

private theorem ec53995_1717_1_1067 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) ec53995_1717_1_8 ec53995_1717_1_213 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_826 p ec53995_1717_1_8 (ec53995_1717_1_99 p) ec53995_1717_1_213 (ec53995_1717_1_1019 p)

private theorem ec53995_1717_1_1068 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) ec53995_1717_1_7 ec53995_1717_1_218 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_813 p ec53995_1717_1_7 (ec53995_1717_1_99 p) ec53995_1717_1_218 (ec53995_1717_1_1020 p)

private theorem ec53995_1717_1_1073 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) ec53995_1717_1_113 ec53995_1717_1_757 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_952 p ec53995_1717_1_113 (ec53995_1717_1_437 p) ec53995_1717_1_757 (ec53995_1717_1_949 p)

private theorem ec53995_1717_1_1076 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481681381252703811823208400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481681381252703811823208400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481681381252703811823208400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_358 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)

private theorem ec53995_1717_1_1077 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481681381252703811823208400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481681381252703811823208400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481681381252703811823208400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_358 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)

private theorem ec53995_1717_1_1078 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_358 (ec53995_1717_1_1065 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)

private theorem ec53995_1717_1_1079 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481681381252703811823208400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481681381252703811823208400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481681381252703811823208400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)

private theorem ec53995_1717_1_1081 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1075 p)

private theorem ec53995_1717_1_1082 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_1075 p)

private theorem ec53995_1717_1_1083 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1075 p)

private theorem ec53995_1717_1_1084 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_1075 p)

private theorem ec53995_1717_1_1085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_1075 p)

private theorem ec53995_1717_1_1086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1075 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_1075 p)

private theorem ec53995_1717_1_1089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)

private theorem ec53995_1717_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)

private theorem ec53995_1717_1_1092 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_220 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)

private theorem ec53995_1717_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_220 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)

private theorem ec53995_1717_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 280924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 280924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 280924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)

private theorem ec53995_1717_1_1095 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_416 (ec53995_1717_1_1066 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)

private theorem ec53995_1717_1_1096 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 280924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 280924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 280924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_416 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)

private theorem ec53995_1717_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1090 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1090 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1090 p n)

private theorem ec53995_1717_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1090 p n)

private theorem ec53995_1717_1_1100 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 280924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 280924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 280924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_416 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)

private theorem ec53995_1717_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_1099 p)

private theorem ec53995_1717_1_1109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 ec53995_1717_1_18 ec53995_1717_1_222 :=
  ec53995_1717_1_771 ec53995_1717_1_18 ec53995_1717_1_37 ec53995_1717_1_222 ec53995_1717_1_1054

private theorem ec53995_1717_1_1114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)

private theorem ec53995_1717_1_1116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_273 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)

private theorem ec53995_1717_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)

private theorem ec53995_1717_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_273 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)

private theorem ec53995_1717_1_1119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_1115 p n)

private theorem ec53995_1717_1_1120 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1115 p n)

private theorem ec53995_1717_1_1121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) ec53995_1717_1_29 ec53995_1717_1_206 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_872 p ec53995_1717_1_29 (ec53995_1717_1_405 p) ec53995_1717_1_206 (ec53995_1717_1_1047 p)

private theorem ec53995_1717_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_1115 p n)

private theorem ec53995_1717_1_1123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1115 p n)

private theorem ec53995_1717_1_1124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1115 p n)

private theorem ec53995_1717_1_1125 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6965244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6965244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6965244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_446 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)

private theorem ec53995_1717_1_1127 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_446 (ec53995_1717_1_1110 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)

private theorem ec53995_1717_1_1128 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837244) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)

private theorem ec53995_1717_1_1129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6965244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6965244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6965244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_446 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)

private theorem ec53995_1717_1_1131 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_449 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)

private theorem ec53995_1717_1_1132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_449 (ec53995_1717_1_1111 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)

private theorem ec53995_1717_1_1133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6965244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6965244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6965244) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)

private theorem ec53995_1717_1_1134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_449 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)

private theorem ec53995_1717_1_1135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_1126 p)

private theorem ec53995_1717_1_1149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1130 p)

private theorem ec53995_1717_1_1150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) ec53995_1717_1_27 ec53995_1717_1_207 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_877 p ec53995_1717_1_27 (ec53995_1717_1_453 p) ec53995_1717_1_207 (ec53995_1717_1_1048 p)

private theorem ec53995_1717_1_1152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_191 (nat_lit 1)) :=
  ec53995_1717_1_767 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_1717_1_1109

private theorem ec53995_1717_1_1153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_1717_1_39 n) (ec53995_1717_1_640 p)) (ec53995_1717_1_818 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_1717_1_39 n) (ec53995_1717_1_640 p) (ec53995_1717_1_238 n ec53995_1717_1_79) (ec53995_1717_1_760 p) (ec53995_1717_1_818 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_1717_1_39 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_1717_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53995_1717_1_39 n) ec53995_1717_1_79 (ec53995_1717_1_760 p) (ec53995_1717_1_760 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_1717_1_760 p)))

private theorem ec53995_1717_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) ec53995_1717_1_401 ec53995_1717_1_570 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_1717_1_401) (Nat.mul n ec53995_1717_1_570) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1136 p ec53995_1717_1_401 ec53995_1717_1_570

private theorem ec53995_1717_1_1155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) ec53995_1717_1_401 ec53995_1717_1_582 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_1717_1_401) (Nat.mul n ec53995_1717_1_582) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1135 p ec53995_1717_1_401 ec53995_1717_1_582

private theorem ec53995_1717_1_1156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) ec53995_1717_1_51 ec53995_1717_1_443 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_952 p ec53995_1717_1_51 ec53995_1717_1_401 ec53995_1717_1_443 (ec53995_1717_1_1073 p)

private theorem ec53995_1717_1_1157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p)) ec53995_1717_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_102 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_876 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4620812416)) (ec53995_1717_1_1121 p)

private theorem ec53995_1717_1_1169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) ec53995_1717_1_2 ec53995_1717_1_257 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_952 p ec53995_1717_1_2 ec53995_1717_1_145 ec53995_1717_1_257 (ec53995_1717_1_1156 p)

private theorem ec53995_1717_1_1170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)

private theorem ec53995_1717_1_1171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481674002555074328002564000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481674002555074328002564000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481674002555074328002564000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)

private theorem ec53995_1717_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481674002555074328002564000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481674002555074328002564000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481674002555074328002564000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_498 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)

private theorem ec53995_1717_1_1174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481674002555074328002564000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481674002555074328002564000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481674002555074328002564000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_498 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)

private theorem ec53995_1717_1_1175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_1172 p n)

private theorem ec53995_1717_1_1183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) ec53995_1717_1_234 (ec53995_1717_1_1008 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1042 p ec53995_1717_1_234 (ec53995_1717_1_405 p) (ec53995_1717_1_1008 p) (ec53995_1717_1_1040 p)

private theorem ec53995_1717_1_1184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p)) ec53995_1717_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_172 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_951 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2449320)) (ec53995_1717_1_1169 p)

private theorem ec53995_1717_1_1186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_314 (ec53995_1717_1_1046 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_314 ec53995_1717_1_401 (ec53995_1717_1_1046 p) (ec53995_1717_1_1078 p)

private theorem ec53995_1717_1_1187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_394 (ec53995_1717_1_1050 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_394 ec53995_1717_1_38 (ec53995_1717_1_1050 p) (ec53995_1717_1_1095 p)

private theorem ec53995_1717_1_1188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_152 (ec53995_1717_1_1009 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1089 p n ec53995_1717_1_152 (ec53995_1717_1_942 p n) (ec53995_1717_1_1009 p n) (ec53995_1717_1_1091 p n)

private theorem ec53995_1717_1_1189 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_1717_1_60 ec53995_1717_1_439 (Nat.add ec53995_1717_1_260 ec53995_1717_1_371) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_130 (nat_lit 0) (ec53995_1717_1_72 ec53995_1717_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_1717_1_539) (ec53995_1717_1_543 ec53995_1717_1_22 ec53995_1717_1_130 ec53995_1717_1_231 ec53995_1717_1_551) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1717_1_539 ec53995_1717_1_260 ec53995_1717_1_371 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1717_1_539 ec53995_1717_1_166 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_539 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_1717_1_539) (ec53995_1717_1_537 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1717_1_899) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1717_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_1717_1_79) ec53995_1717_1_130 ec53995_1717_1_176 ec53995_1717_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1717_1_539 ec53995_1717_1_79 ec53995_1717_1_112 (nat_lit 1000000) (ec53995_1717_1_543 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1717_1_899)) (ec53995_1717_1_537 ec53995_1717_1_22 ec53995_1717_1_130 ec53995_1717_1_231 ec53995_1717_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_1717_1_130 ec53995_1717_1_79 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_1717_1_83)))

private theorem ec53995_1717_1_1190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_1717_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_46 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1717_1_130 (ec53995_1717_1_46 p) (ec53995_1717_1_204 p) ec53995_1717_1_1189

private theorem ec53995_1717_1_1191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_46 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_130 (ec53995_1717_1_46 p) ec53995_1717_1_1189 (ec53995_1717_1_204 p)

private theorem ec53995_1717_1_1192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_52 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_46 p) (ec53995_1717_1_52 p) (ec53995_1717_1_1191 p) (ec53995_1717_1_121 p)

private theorem ec53995_1717_1_1193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_46 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_1717_1_52 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_1717_1_46 p) (ec53995_1717_1_52 p) (ec53995_1717_1_121 p) (ec53995_1717_1_1191 p)

private theorem ec53995_1717_1_1194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_1717_1_52 p) ec53995_1717_1_58) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_1717_1_339 p).1 (ec53995_1717_1_1192 p)

private theorem ec53995_1717_1_1195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_426 (ec53995_1717_1_1087 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_426 ec53995_1717_1_38 (ec53995_1717_1_1087 p) (ec53995_1717_1_1127 p)

private theorem ec53995_1717_1_1196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_418 (ec53995_1717_1_1088 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_418 ec53995_1717_1_38 (ec53995_1717_1_1088 p) (ec53995_1717_1_1132 p)

private theorem ec53995_1717_1_1197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_221 (ec53995_1717_1_1038 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1114 p n ec53995_1717_1_221 (ec53995_1717_1_942 p n) (ec53995_1717_1_1038 p n) (ec53995_1717_1_1117 p n)

private theorem ec53995_1717_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) ec53995_1717_1_194 (ec53995_1717_1_989 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1042 p ec53995_1717_1_194 (ec53995_1717_1_453 p) (ec53995_1717_1_989 p) (ec53995_1717_1_1183 p)

private theorem ec53995_1717_1_1199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_748 p n) (ec53995_1717_1_617 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_1717_1_39 n) (ec53995_1717_1_640 p) (ec53995_1717_1_468 p) (ec53995_1717_1_748 p n) (ec53995_1717_1_617 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_1717_1_238 n (ec53995_1717_1_640 p)) (ec53995_1717_1_748 p n) (ec53995_1717_1_818 p n) (ec53995_1717_1_1153 p n) (ec53995_1717_1_1153 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_1717_1_617 p n)) (ec53995_1717_1_967 p)

private theorem ec53995_1717_1_1200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_114 (ec53995_1717_1_990 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1089 p n ec53995_1717_1_114 (ec53995_1717_1_478 p) (ec53995_1717_1_990 p n) (ec53995_1717_1_1188 p n)

private theorem ec53995_1717_1_1201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_1717_1_453 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_358 ec53995_1717_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1076 p ec53995_1717_1_307 (ec53995_1717_1_453 p) (ec53995_1717_1_1024 p) (ec53995_1717_1_1186 p)

private theorem ec53995_1717_1_1202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_307 (ec53995_1717_1_1024 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_307 (ec53995_1717_1_453 p) (ec53995_1717_1_1024 p) (ec53995_1717_1_1186 p)

private theorem ec53995_1717_1_1203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_368 (ec53995_1717_1_1030 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_368 (ec53995_1717_1_440 p) (ec53995_1717_1_1030 p) (ec53995_1717_1_1187 p)

private theorem ec53995_1717_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) ec53995_1717_1_89 (ec53995_1717_1_959 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1042 p ec53995_1717_1_89 (ec53995_1717_1_404 p) (ec53995_1717_1_959 p) (ec53995_1717_1_1198 p)

private theorem ec53995_1717_1_1205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_198 (ec53995_1717_1_1018 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1114 p n ec53995_1717_1_198 (ec53995_1717_1_478 p) (ec53995_1717_1_1018 p n) (ec53995_1717_1_1197 p n)

private theorem ec53995_1717_1_1206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) (ec53995_1717_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_273 ec53995_1717_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1116 p n ec53995_1717_1_198 (ec53995_1717_1_478 p) (ec53995_1717_1_1018 p n) (ec53995_1717_1_1197 p n)

private theorem ec53995_1717_1_1207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_399 (ec53995_1717_1_1057 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_399 (ec53995_1717_1_440 p) (ec53995_1717_1_1057 p) (ec53995_1717_1_1195 p)

private theorem ec53995_1717_1_1208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_392 (ec53995_1717_1_1055 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_392 (ec53995_1717_1_440 p) (ec53995_1717_1_1055 p) (ec53995_1717_1_1196 p)

private theorem ec53995_1717_1_1209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) ec53995_1717_1_61 (ec53995_1717_1_812 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1042 p ec53995_1717_1_61 (ec53995_1717_1_499 p) (ec53995_1717_1_812 p) (ec53995_1717_1_1204 p)

private theorem ec53995_1717_1_1210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_447 (ec53995_1717_1_1164 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_447 (ec53995_1717_1_654 p) (ec53995_1717_1_1164 p n) (ec53995_1717_1_1170 p n)

private theorem ec53995_1717_1_1211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_49 (ec53995_1717_1_958 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1089 p n ec53995_1717_1_49 (ec53995_1717_1_468 p) (ec53995_1717_1_958 p n) (ec53995_1717_1_1200 p n)

private theorem ec53995_1717_1_1212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_254 (ec53995_1717_1_998 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_254 (ec53995_1717_1_404 p) (ec53995_1717_1_998 p) (ec53995_1717_1_1202 p)

private theorem ec53995_1717_1_1213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_347 (ec53995_1717_1_1006 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_347 (ec53995_1717_1_96 p) (ec53995_1717_1_1006 p) (ec53995_1717_1_1203 p)

private theorem ec53995_1717_1_1214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) ec53995_1717_1_14 (ec53995_1717_1_578 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1042 p ec53995_1717_1_14 (ec53995_1717_1_456 p) (ec53995_1717_1_578 p) (ec53995_1717_1_1209 p)

private theorem ec53995_1717_1_1215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_87 (ec53995_1717_1_996 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1114 p n ec53995_1717_1_87 (ec53995_1717_1_468 p) (ec53995_1717_1_996 p n) (ec53995_1717_1_1205 p n)

private theorem ec53995_1717_1_1216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_32 (ec53995_1717_1_690 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1089 p n ec53995_1717_1_32 (ec53995_1717_1_748 p n) (ec53995_1717_1_690 p) (ec53995_1717_1_1211 p n)

private theorem ec53995_1717_1_1217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_366 (ec53995_1717_1_1028 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_366 (ec53995_1717_1_491 p) (ec53995_1717_1_1028 p) (ec53995_1717_1_1208 p)

private theorem ec53995_1717_1_1218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_374 (ec53995_1717_1_1029 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_374 (ec53995_1717_1_491 p) (ec53995_1717_1_1029 p) (ec53995_1717_1_1207 p)

private theorem ec53995_1717_1_1219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_179 (ec53995_1717_1_969 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_179 (ec53995_1717_1_499 p) (ec53995_1717_1_969 p) (ec53995_1717_1_1212 p)

private theorem ec53995_1717_1_1220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)) (ec53995_1717_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_416 ec53995_1717_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1096 p ec53995_1717_1_331 (ec53995_1717_1_99 p) (ec53995_1717_1_994 p) (ec53995_1717_1_1213 p)

private theorem ec53995_1717_1_1221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_331 (ec53995_1717_1_994 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_331 (ec53995_1717_1_99 p) (ec53995_1717_1_994 p) (ec53995_1717_1_1213 p)

private theorem ec53995_1717_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_48 (ec53995_1717_1_912 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1114 p n ec53995_1717_1_48 (ec53995_1717_1_748 p n) (ec53995_1717_1_912 p n) (ec53995_1717_1_1215 p n)

private theorem ec53995_1717_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_92 (ec53995_1717_1_857 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_92 (ec53995_1717_1_456 p) (ec53995_1717_1_857 p) (ec53995_1717_1_1219 p)

private theorem ec53995_1717_1_1224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_277 (ec53995_1717_1_976 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_277 ec53995_1717_1_200 (ec53995_1717_1_976 p) (ec53995_1717_1_1221 p)

private theorem ec53995_1717_1_1225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_422 (ec53995_1717_1_1159 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_422 (ec53995_1717_1_70 n) (ec53995_1717_1_1159 p n) (ec53995_1717_1_1210 p n)

private theorem ec53995_1717_1_1226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_361 (ec53995_1717_1_997 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_361 (ec53995_1717_1_437 p) (ec53995_1717_1_997 p) (ec53995_1717_1_1217 p)

private theorem ec53995_1717_1_1227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_350 (ec53995_1717_1_1007 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_350 (ec53995_1717_1_96 p) (ec53995_1717_1_1007 p) (ec53995_1717_1_1218 p)

private theorem ec53995_1717_1_1228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_62 (ec53995_1717_1_686 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_62 (ec53995_1717_1_406 p) (ec53995_1717_1_686 p) (ec53995_1717_1_1223 p)

private theorem ec53995_1717_1_1229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_28 (ec53995_1717_1_688 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1114 p n ec53995_1717_1_28 (ec53995_1717_1_617 p n) (ec53995_1717_1_688 p) (ec53995_1717_1_1222 p n)

private theorem ec53995_1717_1_1230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_245 ec53995_1717_1_868 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_245 (ec53995_1717_1_434 p) ec53995_1717_1_868 (ec53995_1717_1_1224 p)

private theorem ec53995_1717_1_1231 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_337 (ec53995_1717_1_982 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_337 (ec53995_1717_1_96 p) (ec53995_1717_1_982 p) (ec53995_1717_1_1226 p)

private theorem ec53995_1717_1_1232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_327 (ec53995_1717_1_993 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_327 (ec53995_1717_1_99 p) (ec53995_1717_1_993 p) (ec53995_1717_1_1227 p)

private theorem ec53995_1717_1_1233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) (ec53995_1717_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_446 ec53995_1717_1_327) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1129 p ec53995_1717_1_327 (ec53995_1717_1_99 p) (ec53995_1717_1_993 p) (ec53995_1717_1_1227 p)

private theorem ec53995_1717_1_1234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) ec53995_1717_1_9 ec53995_1717_1_250 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1079 p ec53995_1717_1_9 (ec53995_1717_1_500 p) ec53995_1717_1_250 (ec53995_1717_1_1228 p)

private theorem ec53995_1717_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_149 ec53995_1717_1_808 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_149 ec53995_1717_1_40 ec53995_1717_1_808 (ec53995_1717_1_1230 p)

private theorem ec53995_1717_1_1236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p)) ec53995_1717_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_358 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1077 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481681381252703811823208400)) (ec53995_1717_1_1234 p)

private theorem ec53995_1717_1_1237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_298 ec53995_1717_1_961 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_298 (ec53995_1717_1_99 p) ec53995_1717_1_961 (ec53995_1717_1_1231 p)

private theorem ec53995_1717_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) (ec53995_1717_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_449 ec53995_1717_1_298) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1134 p ec53995_1717_1_298 (ec53995_1717_1_99 p) ec53995_1717_1_961 (ec53995_1717_1_1231 p)

private theorem ec53995_1717_1_1239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_295 (ec53995_1717_1_977 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_295 ec53995_1717_1_200 (ec53995_1717_1_977 p) (ec53995_1717_1_1232 p)

private theorem ec53995_1717_1_1240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_395 (ec53995_1717_1_1151 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_395 (ec53995_1717_1_756 p n) (ec53995_1717_1_1151 p n) (ec53995_1717_1_1225 p n)

private theorem ec53995_1717_1_1241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_95 ec53995_1717_1_533 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_95 ec53995_1717_1_401 ec53995_1717_1_533 (ec53995_1717_1_1235 p)

private theorem ec53995_1717_1_1242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_401) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_416 ec53995_1717_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1100 p ec53995_1717_1_95 ec53995_1717_1_401 ec53995_1717_1_533 (ec53995_1717_1_1235 p)

private theorem ec53995_1717_1_1243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_228 ec53995_1717_1_869 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_228 ec53995_1717_1_200 ec53995_1717_1_869 (ec53995_1717_1_1237 p)

private theorem ec53995_1717_1_1244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_68 ec53995_1717_1_387 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_68 ec53995_1717_1_36 ec53995_1717_1_387 (ec53995_1717_1_1241 p)

private theorem ec53995_1717_1_1245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_244 ec53995_1717_1_864 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_244 (ec53995_1717_1_434 p) ec53995_1717_1_864 (ec53995_1717_1_1239 p)

private theorem ec53995_1717_1_1246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) ec53995_1717_1_5 ec53995_1717_1_187 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1094 p ec53995_1717_1_5 ec53995_1717_1_79 ec53995_1717_1_187 (ec53995_1717_1_1244 p)

private theorem ec53995_1717_1_1247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_167 ec53995_1717_1_809 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_167 ec53995_1717_1_40 ec53995_1717_1_809 (ec53995_1717_1_1243 p)

private theorem ec53995_1717_1_1248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_178 ec53995_1717_1_804 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_178 ec53995_1717_1_40 ec53995_1717_1_804 (ec53995_1717_1_1245 p)

private theorem ec53995_1717_1_1249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_367 (ec53995_1717_1_1112 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_367 (ec53995_1717_1_453 p) (ec53995_1717_1_1112 p n) (ec53995_1717_1_1240 p n)

private theorem ec53995_1717_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_1717_1_453 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_498 ec53995_1717_1_367) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1174 p n ec53995_1717_1_367 (ec53995_1717_1_453 p) (ec53995_1717_1_1112 p n) (ec53995_1717_1_1240 p n)

private theorem ec53995_1717_1_1251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) ec53995_1717_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_449 ec53995_1717_1_108) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1134 p ec53995_1717_1_108 ec53995_1717_1_401 ec53995_1717_1_552 (ec53995_1717_1_1247 p)

private theorem ec53995_1717_1_1252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_108 ec53995_1717_1_552 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_108 ec53995_1717_1_401 ec53995_1717_1_552 (ec53995_1717_1_1247 p)

private theorem ec53995_1717_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_401) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_449 ec53995_1717_1_108) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1131 p ec53995_1717_1_108 ec53995_1717_1_401 ec53995_1717_1_552 (ec53995_1717_1_1247 p)

private theorem ec53995_1717_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) ec53995_1717_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_446 ec53995_1717_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1129 p ec53995_1717_1_107 ec53995_1717_1_401 ec53995_1717_1_536 (ec53995_1717_1_1248 p)

private theorem ec53995_1717_1_1255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_401) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_446 ec53995_1717_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1125 p ec53995_1717_1_107 ec53995_1717_1_401 ec53995_1717_1_536 (ec53995_1717_1_1248 p)

private theorem ec53995_1717_1_1256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_107 ec53995_1717_1_536 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_107 ec53995_1717_1_401 ec53995_1717_1_536 (ec53995_1717_1_1248 p)

private theorem ec53995_1717_1_1257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_63 ec53995_1717_1_384 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_63 ec53995_1717_1_36 ec53995_1717_1_384 (ec53995_1717_1_1252 p)

private theorem ec53995_1717_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_44 ec53995_1717_1_388 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_44 ec53995_1717_1_36 ec53995_1717_1_388 (ec53995_1717_1_1256 p)

private theorem ec53995_1717_1_1259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_351 (ec53995_1717_1_1069 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_351 (ec53995_1717_1_499 p) (ec53995_1717_1_1069 p n) (ec53995_1717_1_1249 p n)

private theorem ec53995_1717_1_1260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) ec53995_1717_1_21 ec53995_1717_1_157 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1128 p ec53995_1717_1_21 ec53995_1717_1_79 ec53995_1717_1_157 (ec53995_1717_1_1257 p)

private theorem ec53995_1717_1_1261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) ec53995_1717_1_24 ec53995_1717_1_186 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1133 p ec53995_1717_1_24 ec53995_1717_1_79 ec53995_1717_1_186 (ec53995_1717_1_1258 p)

private theorem ec53995_1717_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (ec53995_1717_1_406 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_498 ec53995_1717_1_329) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1173 p n ec53995_1717_1_329 (ec53995_1717_1_406 p) (ec53995_1717_1_1049 p n) (ec53995_1717_1_1259 p n)

private theorem ec53995_1717_1_1263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_329 (ec53995_1717_1_1049 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_329 (ec53995_1717_1_406 p) (ec53995_1717_1_1049 p n) (ec53995_1717_1_1259 p n)

private theorem ec53995_1717_1_1264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_303 (ec53995_1717_1_1032 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_303 (ec53995_1717_1_458 p) (ec53995_1717_1_1032 p n) (ec53995_1717_1_1263 p n)

private theorem ec53995_1717_1_1265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_216 (ec53995_1717_1_995 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_216 (ec53995_1717_1_635 p n) (ec53995_1717_1_995 p) (ec53995_1717_1_1264 p n)

private theorem ec53995_1717_1_1266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_183 (ec53995_1717_1_968 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_183 (ec53995_1717_1_404 p) (ec53995_1717_1_968 p) (ec53995_1717_1_1265 p n)

private theorem ec53995_1717_1_1267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_97 (ec53995_1717_1_866 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_97 ec53995_1717_1_401 (ec53995_1717_1_866 p) (ec53995_1717_1_1266 p n)

private theorem ec53995_1717_1_1268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_55 (ec53995_1717_1_692 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_55 (ec53995_1717_1_456 p) (ec53995_1717_1_692 p) (ec53995_1717_1_1267 p n)

private theorem ec53995_1717_1_1269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_788 ec53995_1717_1_811) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1083 p ec53995_1717_1_788 ec53995_1717_1_811 Bool.true Bool.false (ec53995_1717_1_1081 p ec53995_1717_1_409 ec53995_1717_1_135 ec53995_1717_1_596 ec53995_1717_1_398 (ec53995_1717_1_1082 p ec53995_1717_1_401 ec53995_1717_1_575 (nat_lit 100) (ec53995_1717_1_1076 p ec53995_1717_1_314 ec53995_1717_1_401 (ec53995_1717_1_1046 p) (ec53995_1717_1_1078 p))) (ec53995_1717_1_1086 p ec53995_1717_1_79 ec53995_1717_1_365 (nat_lit 70) (ec53995_1717_1_1236 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec53995_1717_1_1084 p ec53995_1717_1_800 Bool.false (nat_lit 99) (ec53995_1717_1_1085 p (ec53995_1717_1_453 p) (ec53995_1717_1_499 p) ec53995_1717_1_550 ec53995_1717_1_497 (ec53995_1717_1_1201 p) (ec53995_1717_1_1077 p ec53995_1717_1_179 (ec53995_1717_1_499 p) (ec53995_1717_1_969 p) (ec53995_1717_1_1212 p)) (ec53995_1717_1_479 p)))

private theorem ec53995_1717_1_1270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_768 (Nat.add ec53995_1717_1_563 ec53995_1717_1_913) (Bool.or Bool.true Bool.true) :=
  ec53995_1717_1_773 ec53995_1717_1_563 ec53995_1717_1_913 Bool.true Bool.true (ec53995_1717_1_776 ec53995_1717_1_509 Bool.true (nat_lit 38399) (ec53995_1717_1_775 ec53995_1717_1_132 ec53995_1717_1_86 ec53995_1717_1_270 ec53995_1717_1_334 (ec53995_1717_1_859 (nat_lit 69) ec53995_1717_1_1152) (ec53995_1717_1_774 ec53995_1717_1_37 ec53995_1717_1_305 (nat_lit 100) (ec53995_1717_1_770 ec53995_1717_1_18 ec53995_1717_1_37 ec53995_1717_1_222 ec53995_1717_1_1054)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53995_1717_1_103 ec53995_1717_1_725 (Nat.add ec53995_1717_1_512 ec53995_1717_1_476) ec53995_1717_1_132 ec53995_1717_1_86 (Nat.mul (nat_lit 69) ec53995_1717_1_211) (Nat.mul (nat_lit 100) ec53995_1717_1_182) (ec53995_1717_1_795 ec53995_1717_1_79 ec53995_1717_1_211 (nat_lit 69) (ec53995_1717_1_787 ec53995_1717_1_20 ec53995_1717_1_79 ec53995_1717_1_174 ec53995_1717_1_1004)) (ec53995_1717_1_794 ec53995_1717_1_37 ec53995_1717_1_182 (nat_lit 100) (ec53995_1717_1_783 (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_1717_1_1052)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1717_1_779 ec53995_1717_1_512 ec53995_1717_1_476 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_779 ec53995_1717_1_132 ec53995_1717_1_409 ec53995_1717_1_280 ec53995_1717_1_313 (ec53995_1717_1_794 ec53995_1717_1_79 ec53995_1717_1_215 (nat_lit 69) (ec53995_1717_1_783 ec53995_1717_1_20 ec53995_1717_1_79 ec53995_1717_1_174 ec53995_1717_1_1004)) (ec53995_1717_1_795 ec53995_1717_1_401 ec53995_1717_1_288 (nat_lit 100) (ec53995_1717_1_787 ec53995_1717_1_65 ec53995_1717_1_401 ec53995_1717_1_386 ec53995_1717_1_789)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1717_1_779 ec53995_1717_1_430 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1717_1_779 ec53995_1717_1_401 ec53995_1717_1_37 ec53995_1717_1_283 ec53995_1717_1_175 (ec53995_1717_1_783 ec53995_1717_1_65 ec53995_1717_1_401 ec53995_1717_1_386 ec53995_1717_1_789) (ec53995_1717_1_787 (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_1717_1_1052) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53995_1717_1_773 ec53995_1717_1_587 ec53995_1717_1_758 Bool.true Bool.false (ec53995_1717_1_776 ec53995_1717_1_560 Bool.true (nat_lit 99) (ec53995_1717_1_775 ec53995_1717_1_137 ec53995_1717_1_74 ec53995_1717_1_300 ec53995_1717_1_345 (ec53995_1717_1_859 (nat_lit 61479) ec53995_1717_1_1152) (ec53995_1717_1_774 ec53995_1717_1_36 ec53995_1717_1_320 (nat_lit 6400) (ec53995_1717_1_770 ec53995_1717_1_59 ec53995_1717_1_36 ec53995_1717_1_383 ec53995_1717_1_999)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53995_1717_1_104 ec53995_1717_1_553 (Nat.add ec53995_1717_1_531 ec53995_1717_1_526) ec53995_1717_1_137 ec53995_1717_1_74 (Nat.mul (nat_lit 61479) ec53995_1717_1_153) (Nat.mul (nat_lit 6400) ec53995_1717_1_241) (ec53995_1717_1_655 ec53995_1717_1_79 ec53995_1717_1_153 (nat_lit 61479) (ec53995_1717_1_644 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_1717_1_1013)) (ec53995_1717_1_656 ec53995_1717_1_36 ec53995_1717_1_241 (nat_lit 6400) (ec53995_1717_1_649 ec53995_1717_1_30 ec53995_1717_1_36 ec53995_1717_1_242 ec53995_1717_1_970)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1717_1_645 ec53995_1717_1_531 ec53995_1717_1_526 Bool.true Bool.false (ec53995_1717_1_668 ec53995_1717_1_493 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_645 ec53995_1717_1_120 ec53995_1717_1_78 ec53995_1717_1_256 ec53995_1717_1_317 (ec53995_1717_1_656 ec53995_1717_1_79 ec53995_1717_1_160 (nat_lit 20493) (ec53995_1717_1_649 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_1717_1_1013)) (ec53995_1717_1_655 ec53995_1717_1_40 ec53995_1717_1_290 (nat_lit 12800) (ec53995_1717_1_644 ec53995_1717_1_45 ec53995_1717_1_40 ec53995_1717_1_385 ec53995_1717_1_646)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53995_1717_1_90 ec53995_1717_1_726 (Nat.add ec53995_1717_1_527 ec53995_1717_1_564) ec53995_1717_1_120 ec53995_1717_1_78 (Nat.mul (nat_lit 20493) ec53995_1717_1_181) (Nat.mul (nat_lit 12800) ec53995_1717_1_212) (ec53995_1717_1_796 ec53995_1717_1_79 ec53995_1717_1_181 (nat_lit 20493) (ec53995_1717_1_791 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_1717_1_1053)) (ec53995_1717_1_799 ec53995_1717_1_40 ec53995_1717_1_212 (nat_lit 12800) (ec53995_1717_1_781 ec53995_1717_1_17 ec53995_1717_1_40 ec53995_1717_1_235 ec53995_1717_1_1005)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1717_1_785 ec53995_1717_1_527 ec53995_1717_1_564 Bool.true Bool.false (ec53995_1717_1_798 ec53995_1717_1_495 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_785 ec53995_1717_1_132 ec53995_1717_1_409 ec53995_1717_1_249 ec53995_1717_1_332 (ec53995_1717_1_799 ec53995_1717_1_79 ec53995_1717_1_162 (nat_lit 69) (ec53995_1717_1_781 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_1717_1_1053)) (ec53995_1717_1_796 ec53995_1717_1_401 ec53995_1717_1_272 (nat_lit 100) (ec53995_1717_1_791 ec53995_1717_1_47 ec53995_1717_1_401 ec53995_1717_1_382 ec53995_1717_1_793)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_1717_1_798 ec53995_1717_1_523 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_1717_1_785 ec53995_1717_1_425 ec53995_1717_1_77 ec53995_1717_1_330 ec53995_1717_1_296 (ec53995_1717_1_799 ec53995_1717_1_401 ec53995_1717_1_301 (nat_lit 594) (ec53995_1717_1_781 ec53995_1717_1_47 ec53995_1717_1_401 ec53995_1717_1_382 ec53995_1717_1_793)) (ec53995_1717_1_796 ec53995_1717_1_40 ec53995_1717_1_247 (nat_lit 256) (ec53995_1717_1_791 ec53995_1717_1_17 ec53995_1717_1_40 ec53995_1717_1_235 ec53995_1717_1_1005)) ec53995_1717_1_265)))))) (ec53995_1717_1_668 ec53995_1717_1_492 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1717_1_645 ec53995_1717_1_80 ec53995_1717_1_36 ec53995_1717_1_336 ec53995_1717_1_214 (ec53995_1717_1_656 ec53995_1717_1_40 ec53995_1717_1_274 (nat_lit 6) (ec53995_1717_1_649 ec53995_1717_1_45 ec53995_1717_1_40 ec53995_1717_1_385 ec53995_1717_1_646)) (ec53995_1717_1_644 ec53995_1717_1_30 ec53995_1717_1_36 ec53995_1717_1_242 ec53995_1717_1_970) ec53995_1717_1_129)))))) (ec53995_1717_1_776 ec53995_1717_1_746 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1717_1_768 ec53995_1717_1_224 ec53995_1717_1_38 ec53995_1717_1_541 ec53995_1717_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53995_1717_1_768 ec53995_1717_1_71 ec53995_1717_1_36 ec53995_1717_1_318 ec53995_1717_1_324 (ec53995_1717_1_778 ec53995_1717_1_37 ec53995_1717_1_289 (nat_lit 6) (ec53995_1717_1_767 ec53995_1717_1_18 ec53995_1717_1_37 ec53995_1717_1_222 ec53995_1717_1_1054)) (ec53995_1717_1_767 ec53995_1717_1_59 ec53995_1717_1_36 ec53995_1717_1_383 ec53995_1717_1_999)) (ec53995_1717_1_770 ec53995_1717_1_94 ec53995_1717_1_38 ec53995_1717_1_549 ec53995_1717_1_772) ec53995_1717_1_264)))

private theorem ec53995_1717_1_1271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) ec53995_1717_1_13 ec53995_1717_1_232 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1171 p n ec53995_1717_1_13 (ec53995_1717_1_500 p) ec53995_1717_1_232 (ec53995_1717_1_1268 p n)

private theorem ec53995_1717_1_1272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_1717_1_500 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_498 ec53995_1717_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1174 p n ec53995_1717_1_13 (ec53995_1717_1_500 p) ec53995_1717_1_232 (ec53995_1717_1_1268 p n)

private theorem ec53995_1717_1_1273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (ec53995_1717_1_500 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_498 ec53995_1717_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1173 p n ec53995_1717_1_13 (ec53995_1717_1_500 p) ec53995_1717_1_232 (ec53995_1717_1_1268 p n)

private theorem ec53995_1717_1_1274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LE.le Real Real.instLE (ec53995_1717_1_70 n) (ec53995_1717_1_458 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_753 ec53995_1717_1_652) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_1172 p n) (ec53995_1717_1_70 n) (ec53995_1717_1_458 p) ec53995_1717_1_753 ec53995_1717_1_652 (ec53995_1717_1_1174 p n ec53995_1717_1_422 (ec53995_1717_1_70 n) (ec53995_1717_1_1159 p n) (ec53995_1717_1_1210 p n)) (ec53995_1717_1_1173 p n ec53995_1717_1_303 (ec53995_1717_1_458 p) (ec53995_1717_1_1032 p n) (ec53995_1717_1_1263 p n))

private theorem ec53995_1717_1_1275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) ec53995_1717_1_135 ec53995_1717_1_556 → @LT.lt Real Real.instLT ec53995_1717_1_409 ec53995_1717_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_618 ec53995_1717_1_556) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1177 p n ec53995_1717_1_409 ec53995_1717_1_135 ec53995_1717_1_618 ec53995_1717_1_556 (ec53995_1717_1_1175 p n ec53995_1717_1_401 ec53995_1717_1_591 (nat_lit 100) (ec53995_1717_1_1174 p n ec53995_1717_1_97 ec53995_1717_1_401 (ec53995_1717_1_866 p) (ec53995_1717_1_1266 p n)))

private theorem ec53995_1717_1_1276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_36 ec53995_1717_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_619 ec53995_1717_1_561) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1143 p ec53995_1717_1_80 ec53995_1717_1_36 ec53995_1717_1_619 ec53995_1717_1_561 (ec53995_1717_1_1140 p ec53995_1717_1_40 ec53995_1717_1_606 (nat_lit 6) (ec53995_1717_1_1131 p ec53995_1717_1_167 ec53995_1717_1_40 ec53995_1717_1_809 (ec53995_1717_1_1243 p))) (ec53995_1717_1_1134 p ec53995_1717_1_63 ec53995_1717_1_36 ec53995_1717_1_384 (ec53995_1717_1_1252 p))

private theorem ec53995_1717_1_1277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_619 ec53995_1717_1_561) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1276 p ec53995_1717_1_129

private theorem ec53995_1717_1_1278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_1717_1_425 ec53995_1717_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_598 ec53995_1717_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1148 p ec53995_1717_1_425 ec53995_1717_1_77 ec53995_1717_1_598 ec53995_1717_1_622 (ec53995_1717_1_1140 p ec53995_1717_1_401 ec53995_1717_1_581 (nat_lit 594) (ec53995_1717_1_1253 p)) (ec53995_1717_1_1136 p ec53995_1717_1_40 ec53995_1717_1_597 (nat_lit 256) (ec53995_1717_1_1134 p ec53995_1717_1_167 ec53995_1717_1_40 ec53995_1717_1_809 (ec53995_1717_1_1243 p)))

private theorem ec53995_1717_1_1279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_598 ec53995_1717_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1278 p ec53995_1717_1_265

private theorem ec53995_1717_1_1280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_36 ec53995_1717_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_621 ec53995_1717_1_557) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1142 p ec53995_1717_1_80 ec53995_1717_1_36 ec53995_1717_1_621 ec53995_1717_1_557 (ec53995_1717_1_1145 p ec53995_1717_1_40 ec53995_1717_1_599 (nat_lit 6) (ec53995_1717_1_1125 p ec53995_1717_1_178 ec53995_1717_1_40 ec53995_1717_1_804 (ec53995_1717_1_1245 p))) (ec53995_1717_1_1129 p ec53995_1717_1_44 ec53995_1717_1_36 ec53995_1717_1_388 (ec53995_1717_1_1256 p))

private theorem ec53995_1717_1_1281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_621 ec53995_1717_1_557) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1280 p ec53995_1717_1_129

private theorem ec53995_1717_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_753 ec53995_1717_1_652) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (hn : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) ↦ ec53995_1717_1_1274 p n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec53995_1717_1_39 n) (ec53995_1717_1_417 p) hn (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_406 p) (ec53995_1717_1_458 p) (ec53995_1717_1_82 p ec53995_1717_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 15))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_1717_1_458 p) (ec53995_1717_1_406 p) (ec53995_1717_1_433 p))))

private theorem ec53995_1717_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_38 ec53995_1717_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_782 ec53995_1717_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1103 p ec53995_1717_1_224 ec53995_1717_1_38 ec53995_1717_1_782 ec53995_1717_1_702 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1717_1_1099 p) ec53995_1717_1_71 ec53995_1717_1_36 ec53995_1717_1_486 ec53995_1717_1_517 (ec53995_1717_1_1102 p ec53995_1717_1_37 ec53995_1717_1_462 (nat_lit 6) (ec53995_1717_1_1100 p (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 280924)) (ec53995_1717_1_1246 p))) (ec53995_1717_1_1100 p ec53995_1717_1_68 ec53995_1717_1_36 ec53995_1717_1_387 (ec53995_1717_1_1241 p))) (ec53995_1717_1_1096 p ec53995_1717_1_394 ec53995_1717_1_38 (ec53995_1717_1_1050 p) (ec53995_1717_1_1095 p))

private theorem ec53995_1717_1_1284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_782 ec53995_1717_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1283 p ec53995_1717_1_264

private theorem ec53995_1717_1_1285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_1717_1_425 ec53995_1717_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_593 ec53995_1717_1_611) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1146 p ec53995_1717_1_425 ec53995_1717_1_77 ec53995_1717_1_593 ec53995_1717_1_611 (ec53995_1717_1_1145 p ec53995_1717_1_401 ec53995_1717_1_573 (nat_lit 594) (ec53995_1717_1_1255 p)) (ec53995_1717_1_1135 p ec53995_1717_1_40 ec53995_1717_1_602 (nat_lit 256) (ec53995_1717_1_1129 p ec53995_1717_1_178 ec53995_1717_1_40 ec53995_1717_1_804 (ec53995_1717_1_1245 p)))

private theorem ec53995_1717_1_1286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_593 ec53995_1717_1_611) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1285 p ec53995_1717_1_265

private theorem ec53995_1717_1_1287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_499 p) (ec53995_1717_1_453 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_715 ec53995_1717_1_695) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1176 p n (ec53995_1717_1_453 p) (ec53995_1717_1_499 p) ec53995_1717_1_715 ec53995_1717_1_695 (ec53995_1717_1_1250 p n) (ec53995_1717_1_1173 p n ec53995_1717_1_351 (ec53995_1717_1_499 p) (ec53995_1717_1_1069 p n) (ec53995_1717_1_1249 p n))

private theorem ec53995_1717_1_1288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_715 ec53995_1717_1_695) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1287 p n (ec53995_1717_1_479 p)

private theorem ec53995_1717_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.mul (Nat.succ (nat_lit 31999)) ec53995_1717_1_848) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1144 p ec53995_1717_1_848 Bool.false (nat_lit 31999) (ec53995_1717_1_1277 p)

private theorem ec53995_1717_1_1290 :
    @LT.lt Real Real.instLT ec53995_1717_1_142 ec53995_1717_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53995_1717_1_191 ec53995_1717_1_691 (Nat.add ec53995_1717_1_563 ec53995_1717_1_913) ec53995_1717_1_142 ec53995_1717_1_85 (Nat.mul (nat_lit 3519) ec53995_1717_1_205) (Nat.mul (nat_lit 256) ec53995_1717_1_355) (ec53995_1717_1_774 ec53995_1717_1_79 ec53995_1717_1_205 (nat_lit 3519) (ec53995_1717_1_770 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_1717_1_1109)) (ec53995_1717_1_778 ec53995_1717_1_38 ec53995_1717_1_355 (nat_lit 256) (ec53995_1717_1_767 ec53995_1717_1_94 ec53995_1717_1_38 ec53995_1717_1_549 ec53995_1717_1_772)) (nat_lit 2499) ((by decide +kernel)) ec53995_1717_1_1270

private theorem ec53995_1717_1_1291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.mul (Nat.succ (nat_lit 749)) ec53995_1717_1_860) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1144 p ec53995_1717_1_860 Bool.false (nat_lit 749) (ec53995_1717_1_1279 p)

private theorem ec53995_1717_1_1292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.mul (Nat.succ (nat_lit 31999)) ec53995_1717_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1139 p ec53995_1717_1_849 Bool.false (nat_lit 31999) (ec53995_1717_1_1281 p)

private theorem ec53995_1717_1_1293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_498 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1174 p n (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481674002555074328002564000)) (ec53995_1717_1_1271 p n)

private theorem ec53995_1717_1_1294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) ec53995_1717_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_498 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1173 p n (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481674002555074328002564000)) (ec53995_1717_1_1271 p n)

private theorem ec53995_1717_1_1295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_1717_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1105 p ec53995_1717_1_962 Bool.false (nat_lit 1279) (ec53995_1717_1_1284 p)

private theorem ec53995_1717_1_1296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.mul (Nat.succ (nat_lit 749)) ec53995_1717_1_858) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1139 p ec53995_1717_1_858 Bool.false (nat_lit 749) (ec53995_1717_1_1286 p)

private theorem ec53995_1717_1_1297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_889 ec53995_1717_1_911) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_889 ec53995_1717_1_911 Bool.false Bool.false (ec53995_1717_1_1105 p ec53995_1717_1_870 Bool.false (nat_lit 127) (ec53995_1717_1_1103 p (ec53995_1717_1_164 p) (ec53995_1717_1_434 p) ec53995_1717_1_660 ec53995_1717_1_600 (ec53995_1717_1_1102 p (ec53995_1717_1_99 p) ec53995_1717_1_643 (nat_lit 50) (ec53995_1717_1_1100 p ec53995_1717_1_331 (ec53995_1717_1_99 p) (ec53995_1717_1_994 p) (ec53995_1717_1_1213 p))) (ec53995_1717_1_1096 p ec53995_1717_1_245 (ec53995_1717_1_434 p) ec53995_1717_1_868 (ec53995_1717_1_1224 p)) (ec53995_1717_1_341 p))) (ec53995_1717_1_1105 p ec53995_1717_1_897 Bool.false (nat_lit 1279) (ec53995_1717_1_1103 p ec53995_1717_1_38 ec53995_1717_1_200 ec53995_1717_1_697 ec53995_1717_1_612 (ec53995_1717_1_1100 p ec53995_1717_1_394 ec53995_1717_1_38 (ec53995_1717_1_1050 p) (ec53995_1717_1_1095 p)) (ec53995_1717_1_1096 p ec53995_1717_1_277 ec53995_1717_1_200 (ec53995_1717_1_976 p) (ec53995_1717_1_1221 p)) ec53995_1717_1_379))

private theorem ec53995_1717_1_1298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (ec53995_1717_1_473 p) ec53995_1717_1_569 → @Eq Real (ec53995_1717_1_500 p) (ec53995_1717_1_473 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_559 ec53995_1717_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1180 p n (ec53995_1717_1_500 p) (ec53995_1717_1_473 p) ec53995_1717_1_559 ec53995_1717_1_569 (ec53995_1717_1_1272 p n)

private theorem ec53995_1717_1_1299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_37 ec53995_1717_1_401 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_581 ec53995_1717_1_489) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1143 p ec53995_1717_1_401 ec53995_1717_1_37 ec53995_1717_1_581 ec53995_1717_1_489 (ec53995_1717_1_1253 p) (ec53995_1717_1_1134 p (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6837244)) (ec53995_1717_1_1260 p))

private theorem ec53995_1717_1_1300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_581 ec53995_1717_1_489) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1299 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_1717_1_1301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (hn : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_938 Bool.false (nat_lit 99) (ec53995_1717_1_1282 p n hn)

private theorem ec53995_1717_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_37 ec53995_1717_1_401 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_573 ec53995_1717_1_487) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1142 p ec53995_1717_1_401 ec53995_1717_1_37 ec53995_1717_1_573 ec53995_1717_1_487 (ec53995_1717_1_1255 p) (ec53995_1717_1_1129 p (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6965244)) (ec53995_1717_1_1261 p))

private theorem ec53995_1717_1_1303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_573 ec53995_1717_1_487) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1302 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_1717_1_1304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_935) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_935 Bool.false (nat_lit 99) (ec53995_1717_1_1288 p n)

private theorem ec53995_1717_1_1305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) ec53995_1717_1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_855 ec53995_1717_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_855 ec53995_1717_1_1012 Bool.false Bool.false (ec53995_1717_1_1289 p)

private theorem ec53995_1717_1_1306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) ec53995_1717_1_964 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_867 ec53995_1717_1_964) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_867 ec53995_1717_1_964 Bool.false Bool.true (ec53995_1717_1_1291 p)

private theorem ec53995_1717_1_1307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_705 (Nat.add ec53995_1717_1_217 ec53995_1717_1_328) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_705 ec53995_1717_1_142 ec53995_1717_1_85 ec53995_1717_1_217 ec53995_1717_1_328 (ec53995_1717_1_714 ec53995_1717_1_79 ec53995_1717_1_171 (nat_lit 3519) (ec53995_1717_1_712 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_1717_1_1035)) (ec53995_1717_1_720 ec53995_1717_1_38 ec53995_1717_1_278 (nat_lit 256) (ec53995_1717_1_704 ec53995_1717_1_42 ec53995_1717_1_38 ec53995_1717_1_471 ec53995_1717_1_710)) ec53995_1717_1_1290

private theorem ec53995_1717_1_1308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) ec53995_1717_1_988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_966 ec53995_1717_1_988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_966 ec53995_1717_1_988 Bool.false Bool.false (ec53995_1717_1_1295 p)

private theorem ec53995_1717_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) ec53995_1717_1_963 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_865 ec53995_1717_1_963) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_865 ec53995_1717_1_963 Bool.false Bool.true (ec53995_1717_1_1296 p)

private theorem ec53995_1717_1_1310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) ec53995_1717_1_1016 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_856 ec53995_1717_1_1016) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_856 ec53995_1717_1_1016 Bool.false Bool.false (ec53995_1717_1_1292 p)

private theorem ec53995_1717_1_1311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_1717_1_79)) (Nat.mul (nat_lit 18446744073709551616) ec53995_1717_1_519) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1175 p n ec53995_1717_1_79 ec53995_1717_1_519 (nat_lit 18446744073709551616) (ec53995_1717_1_1293 p n)

private theorem ec53995_1717_1_1312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_1717_1_79) (Nat.mul (nat_lit 70) ec53995_1717_1_515) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1178 p n ec53995_1717_1_79 ec53995_1717_1_515 (nat_lit 70) (ec53995_1717_1_1294 p n)

private theorem ec53995_1717_1_1313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_705 ec53995_1717_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_705 (Nat.add ec53995_1717_1_482 ec53995_1717_1_502) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1717_1_705 ec53995_1717_1_482 ec53995_1717_1_502 Bool.true Bool.false ec53995_1717_1_1307

private theorem ec53995_1717_1_1314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.mul (Nat.succ (nat_lit 191999)) ec53995_1717_1_807) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1144 p ec53995_1717_1_807 Bool.false (nat_lit 191999) (ec53995_1717_1_1300 p)

private theorem ec53995_1717_1_1315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_132 ec53995_1717_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_540 ec53995_1717_1_603) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1141 p ec53995_1717_1_132 ec53995_1717_1_409 ec53995_1717_1_540 ec53995_1717_1_603 (ec53995_1717_1_1140 p ec53995_1717_1_79 ec53995_1717_1_508 (nat_lit 69) (ec53995_1717_1_1131 p ec53995_1717_1_21 ec53995_1717_1_79 ec53995_1717_1_157 (ec53995_1717_1_1257 p))) (ec53995_1717_1_1154 p (nat_lit 100) (ec53995_1717_1_1251 p))

private theorem ec53995_1717_1_1316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_540 ec53995_1717_1_603) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1315 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_1717_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.mul (Nat.succ (nat_lit 191999)) ec53995_1717_1_810) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1139 p ec53995_1717_1_810 Bool.false (nat_lit 191999) (ec53995_1717_1_1303 p)

private theorem ec53995_1717_1_1318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_946 ec53995_1717_1_931) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_946 ec53995_1717_1_931 Bool.false Bool.false (ec53995_1717_1_1144 p ec53995_1717_1_939 Bool.false (nat_lit 3199) (ec53995_1717_1_1143 p (ec53995_1717_1_440 p) (ec53995_1717_1_491 p) ec53995_1717_1_718 ec53995_1717_1_699 (ec53995_1717_1_1131 p ec53995_1717_1_392 (ec53995_1717_1_440 p) (ec53995_1717_1_1055 p) (ec53995_1717_1_1196 p)) (ec53995_1717_1_1134 p ec53995_1717_1_366 (ec53995_1717_1_491 p) (ec53995_1717_1_1028 p) (ec53995_1717_1_1208 p)) (ec53995_1717_1_435 p))) (ec53995_1717_1_1144 p ec53995_1717_1_926 Bool.false (nat_lit 3199) (ec53995_1717_1_1143 p (ec53995_1717_1_195 p) (ec53995_1717_1_440 p) ec53995_1717_1_657 ec53995_1717_1_713 (ec53995_1717_1_1140 p (ec53995_1717_1_99 p) ec53995_1717_1_634 (nat_lit 40) (ec53995_1717_1_1131 p ec53995_1717_1_298 (ec53995_1717_1_99 p) ec53995_1717_1_961 (ec53995_1717_1_1231 p))) (ec53995_1717_1_1134 p ec53995_1717_1_392 (ec53995_1717_1_440 p) (ec53995_1717_1_1055 p) (ec53995_1717_1_1196 p)) (ec53995_1717_1_342 p)))

private theorem ec53995_1717_1_1319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_132 ec53995_1717_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_538 ec53995_1717_1_588) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1147 p ec53995_1717_1_132 ec53995_1717_1_409 ec53995_1717_1_538 ec53995_1717_1_588 (ec53995_1717_1_1145 p ec53995_1717_1_79 ec53995_1717_1_520 (nat_lit 69) (ec53995_1717_1_1125 p ec53995_1717_1_24 ec53995_1717_1_79 ec53995_1717_1_186 (ec53995_1717_1_1258 p))) (ec53995_1717_1_1155 p (nat_lit 100) (ec53995_1717_1_1254 p))

private theorem ec53995_1717_1_1320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_538 ec53995_1717_1_588) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1319 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_1717_1_1321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1717_1_71 ec53995_1717_1_36)) (Nat.add ec53995_1717_1_516 ec53995_1717_1_535) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1717_1_1126 p) ec53995_1717_1_71 ec53995_1717_1_36 ec53995_1717_1_516 ec53995_1717_1_535 (ec53995_1717_1_1140 p ec53995_1717_1_37 ec53995_1717_1_496 (nat_lit 6) (ec53995_1717_1_1131 p (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6837244)) (ec53995_1717_1_1260 p))) (ec53995_1717_1_1131 p ec53995_1717_1_63 ec53995_1717_1_36 ec53995_1717_1_384 (ec53995_1717_1_1252 p))

private theorem ec53995_1717_1_1322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_750 ec53995_1717_1_797) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1083 p ec53995_1717_1_750 ec53995_1717_1_797 Bool.false Bool.false (ec53995_1717_1_1084 p ec53995_1717_1_719 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1075 p) (ec53995_1717_1_500 p) (ec53995_1717_1_473 p) ec53995_1717_1_403 ec53995_1717_1_454 (ec53995_1717_1_1076 p ec53995_1717_1_9 (ec53995_1717_1_500 p) ec53995_1717_1_250 (ec53995_1717_1_1228 p)) (ec53995_1717_1_1076 p ec53995_1717_1_92 (ec53995_1717_1_456 p) (ec53995_1717_1_857 p) (ec53995_1717_1_1219 p)) (ec53995_1717_1_465 p))) (ec53995_1717_1_1084 p ec53995_1717_1_769 Bool.false (nat_lit 99) (ec53995_1717_1_1085 p (ec53995_1717_1_404 p) (ec53995_1717_1_456 p) ec53995_1717_1_510 ec53995_1717_1_455 (ec53995_1717_1_1076 p ec53995_1717_1_254 (ec53995_1717_1_404 p) (ec53995_1717_1_998 p) (ec53995_1717_1_1202 p)) (ec53995_1717_1_1077 p ec53995_1717_1_92 (ec53995_1717_1_456 p) (ec53995_1717_1_857 p) (ec53995_1717_1_1219 p)) (ec53995_1717_1_432 p)))

private theorem ec53995_1717_1_1323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1717_1_71 ec53995_1717_1_36)) (Nat.add ec53995_1717_1_521 ec53995_1717_1_548) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1717_1_1130 p) ec53995_1717_1_71 ec53995_1717_1_36 ec53995_1717_1_521 ec53995_1717_1_548 (ec53995_1717_1_1145 p ec53995_1717_1_37 ec53995_1717_1_485 (nat_lit 6) (ec53995_1717_1_1125 p (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6965244)) (ec53995_1717_1_1261 p))) (ec53995_1717_1_1125 p ec53995_1717_1_44 ec53995_1717_1_36 ec53995_1717_1_388 (ec53995_1717_1_1256 p))

private theorem ec53995_1717_1_1324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.mul (Nat.succ (nat_lit 6118)) ec53995_1717_1_841) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1144 p ec53995_1717_1_841 Bool.true (nat_lit 6118) (ec53995_1717_1_1316 p)

private theorem ec53995_1717_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6837244) ec53995_1717_1_449 (Nat.add (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) (Nat.mul (Nat.succ n) (Nat.add (ec53995_1717_1_466 ec53995_1717_1_366) (Nat.add ec53995_1717_1_681 ec53995_1717_1_595))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_729 p) (ec53995_1717_1_491 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p) (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) (ec53995_1717_1_729 p) (ec53995_1717_1_491 p) (Nat.add ec53995_1717_1_681 ec53995_1717_1_595) (ec53995_1717_1_466 ec53995_1717_1_366) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_1126 p) (ec53995_1717_1_437 p) ec53995_1717_1_427 ec53995_1717_1_681 ec53995_1717_1_595 (ec53995_1717_1_1134 p ec53995_1717_1_361 (ec53995_1717_1_437 p) (ec53995_1717_1_997 p) (ec53995_1717_1_1217 p)) (ec53995_1717_1_1154 p (nat_lit 8) (ec53995_1717_1_1251 p))) (ec53995_1717_1_1131 p ec53995_1717_1_366 (ec53995_1717_1_491 p) (ec53995_1717_1_1028 p) (ec53995_1717_1_1208 p))

private theorem ec53995_1717_1_1326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6837244) ec53995_1717_1_449 (Nat.add (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec53995_1717_1_466 ec53995_1717_1_366) (Nat.add ec53995_1717_1_681 ec53995_1717_1_595))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_729 p) (ec53995_1717_1_491 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1325 p (nat_lit 3199)

private theorem ec53995_1717_1_1327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837244) ec53995_1717_1_449 (ec53995_1717_1_1111 p)) (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_729 p) (ec53995_1717_1_491 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1326 p ((by decide +kernel))

private theorem ec53995_1717_1_1328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_948 ec53995_1717_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (hn : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_948 ec53995_1717_1_1003 Bool.false Bool.false (ec53995_1717_1_1301 p n hn)

private theorem ec53995_1717_1_1329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_1717_1_705 (Nat.add ec53995_1717_1_482 ec53995_1717_1_502) (Bool.or Bool.true Bool.false) :=
  ec53995_1717_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1717_1_705 ec53995_1717_1_463 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1717_1_705 ec53995_1717_1_38 ec53995_1717_1_200 ec53995_1717_1_297 ec53995_1717_1_251 (ec53995_1717_1_712 ec53995_1717_1_42 ec53995_1717_1_38 ec53995_1717_1_471 ec53995_1717_1_710) (ec53995_1717_1_704 ec53995_1717_1_31 ec53995_1717_1_200 ec53995_1717_1_239 ec53995_1717_1_986) ec53995_1717_1_379))

private theorem ec53995_1717_1_1330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.mul (Nat.succ (nat_lit 6118)) ec53995_1717_1_840) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1139 p ec53995_1717_1_840 Bool.true (nat_lit 6118) (ec53995_1717_1_1320 p)

private theorem ec53995_1717_1_1331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add (nat_lit 0) ec53995_1717_1_515) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1177 p n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_515 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_1172 p n)) (ec53995_1717_1_1294 p n)

private theorem ec53995_1717_1_1332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add (nat_lit 0) ec53995_1717_1_515) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1331 p n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_1717_1_1333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LT.lt Real Real.instLT (ec53995_1717_1_436 p) (ec53995_1717_1_470 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_694 ec53995_1717_1_715) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1177 p n (ec53995_1717_1_436 p) (ec53995_1717_1_470 p) ec53995_1717_1_694 ec53995_1717_1_715 (ec53995_1717_1_1175 p n (ec53995_1717_1_406 p) ec53995_1717_1_675 (nat_lit 256) (ec53995_1717_1_1174 p n ec53995_1717_1_329 (ec53995_1717_1_406 p) (ec53995_1717_1_1049 p n) (ec53995_1717_1_1259 p n))) (ec53995_1717_1_1250 p n)

private theorem ec53995_1717_1_1334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_756 p n) (ec53995_1717_1_635 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_639 ec53995_1717_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1176 p n (ec53995_1717_1_635 p n) (ec53995_1717_1_756 p n) ec53995_1717_1_639 ec53995_1717_1_739 (ec53995_1717_1_1174 p n ec53995_1717_1_216 (ec53995_1717_1_635 p n) (ec53995_1717_1_995 p) (ec53995_1717_1_1264 p n)) (ec53995_1717_1_1173 p n ec53995_1717_1_395 (ec53995_1717_1_756 p n) (ec53995_1717_1_1151 p n) (ec53995_1717_1_1225 p n))

private theorem ec53995_1717_1_1335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1001 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_947 ec53995_1717_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_947 ec53995_1717_1_1001 Bool.false Bool.false (ec53995_1717_1_1304 p n)

private theorem ec53995_1717_1_1336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (ec53995_1717_1_406 p) ec53995_1717_1_672 → @LT.lt Real Real.instLT ec53995_1717_1_139 (ec53995_1717_1_406 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_542 ec53995_1717_1_672) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1177 p n ec53995_1717_1_139 (ec53995_1717_1_406 p) ec53995_1717_1_542 ec53995_1717_1_672 (ec53995_1717_1_1311 p n)

private theorem ec53995_1717_1_1337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1126 p) ec53995_1717_1_38 ec53995_1717_1_747 → @Eq Real ec53995_1717_1_38 ec53995_1717_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_805 ec53995_1717_1_747) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1143 p ec53995_1717_1_224 ec53995_1717_1_38 ec53995_1717_1_805 ec53995_1717_1_747 (ec53995_1717_1_1321 p)

private theorem ec53995_1717_1_1338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1130 p) ec53995_1717_1_38 ec53995_1717_1_737 → @Eq Real ec53995_1717_1_38 ec53995_1717_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_806 ec53995_1717_1_737) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1142 p ec53995_1717_1_224 ec53995_1717_1_38 ec53995_1717_1_806 ec53995_1717_1_737 (ec53995_1717_1_1323 p)

private theorem ec53995_1717_1_1339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) ec53995_1717_1_1017 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_972 ec53995_1717_1_1017) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1083 p ec53995_1717_1_972 ec53995_1717_1_1017 Bool.false Bool.true (ec53995_1717_1_1322 p)

private theorem ec53995_1717_1_1340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 120418500638768581994086329)) ec53995_1717_1_532) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_532 Bool.true (nat_lit 120418500638768581994086329) (ec53995_1717_1_1332 p n)

private theorem ec53995_1717_1_1341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_654 p) (ec53995_1717_1_500 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_763 ec53995_1717_1_555) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1180 p n (ec53995_1717_1_654 p) (ec53995_1717_1_500 p) ec53995_1717_1_763 ec53995_1717_1_555 (ec53995_1717_1_1174 p n ec53995_1717_1_447 (ec53995_1717_1_654 p) (ec53995_1717_1_1164 p n) (ec53995_1717_1_1170 p n)) (ec53995_1717_1_1273 p n)

private theorem ec53995_1717_1_1342 :
    @LT.lt Real Real.instLT ec53995_1717_1_142 ec53995_1717_1_258 :=
  ec53995_1717_1_185 ec53995_1717_1_614 ec53995_1717_1_777 ec53995_1717_1_142 ec53995_1717_1_258 ec53995_1717_1_229 ec53995_1717_1_275 (ec53995_1717_1_720 ec53995_1717_1_79 ec53995_1717_1_196 (nat_lit 3519) (ec53995_1717_1_704 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_1717_1_1035)) (ec53995_1717_1_714 ec53995_1717_1_200 ec53995_1717_1_248 (nat_lit 256) (ec53995_1717_1_712 ec53995_1717_1_31 ec53995_1717_1_200 ec53995_1717_1_239 ec53995_1717_1_986)) (nat_lit 0) ((by decide +kernel)) ec53995_1717_1_1329

private theorem ec53995_1717_1_1343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_763 ec53995_1717_1_555) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1341 p n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_1717_1_640 p) (ec53995_1717_1_468 p) (ec53995_1717_1_967 p))

private theorem ec53995_1717_1_1344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_38 ec53995_1717_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_805 ec53995_1717_1_747) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1337 p (ec53995_1717_1_1134 p ec53995_1717_1_418 ec53995_1717_1_38 (ec53995_1717_1_1088 p) (ec53995_1717_1_1132 p))

private theorem ec53995_1717_1_1345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_805 ec53995_1717_1_747) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1344 p ec53995_1717_1_264

private theorem ec53995_1717_1_1346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1717_1_38 ec53995_1717_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_806 ec53995_1717_1_737) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1338 p (ec53995_1717_1_1129 p ec53995_1717_1_426 ec53995_1717_1_38 (ec53995_1717_1_1087 p) (ec53995_1717_1_1127 p))

private theorem ec53995_1717_1_1347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_806 ec53995_1717_1_737) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1346 p ec53995_1717_1_264

private theorem ec53995_1717_1_1348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1002 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_583 ec53995_1717_1_1002) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_583 ec53995_1717_1_1002 Bool.true Bool.true (ec53995_1717_1_1340 p n)

private theorem ec53995_1717_1_1349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_738 p) (Nat.add ec53995_1717_1_217 ec53995_1717_1_276) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_738 p) ec53995_1717_1_142 ec53995_1717_1_258 ec53995_1717_1_217 ec53995_1717_1_276 (ec53995_1717_1_751 p ec53995_1717_1_79 ec53995_1717_1_171 (nat_lit 3519) (ec53995_1717_1_742 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1717_1_1037 p))) (ec53995_1717_1_749 p ec53995_1717_1_200 ec53995_1717_1_251 (nat_lit 256) (ec53995_1717_1_740 p ec53995_1717_1_31 ec53995_1717_1_200 ec53995_1717_1_239 (ec53995_1717_1_992 p))) ec53995_1717_1_1342

private theorem ec53995_1717_1_1350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6965244) ec53995_1717_1_446 (Nat.add (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) (Nat.mul (Nat.succ n) (Nat.add (ec53995_1717_1_475 ec53995_1717_1_244) (Nat.add ec53995_1717_1_700 ec53995_1717_1_589))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_752 p) (ec53995_1717_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p) (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) (ec53995_1717_1_752 p) (ec53995_1717_1_434 p) (Nat.add ec53995_1717_1_700 ec53995_1717_1_589) (ec53995_1717_1_475 ec53995_1717_1_244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_1130 p) (ec53995_1717_1_491 p) ec53995_1717_1_427 ec53995_1717_1_700 ec53995_1717_1_589 (ec53995_1717_1_1129 p ec53995_1717_1_374 (ec53995_1717_1_491 p) (ec53995_1717_1_1029 p) (ec53995_1717_1_1207 p)) (ec53995_1717_1_1155 p (nat_lit 8) (ec53995_1717_1_1254 p))) (ec53995_1717_1_1125 p ec53995_1717_1_244 (ec53995_1717_1_434 p) ec53995_1717_1_864 (ec53995_1717_1_1239 p))

private theorem ec53995_1717_1_1351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6965244) ec53995_1717_1_446 (Nat.add (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec53995_1717_1_475 ec53995_1717_1_244) (Nat.add ec53995_1717_1_700 ec53995_1717_1_589))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_752 p) (ec53995_1717_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1350 p (nat_lit 3199)

private theorem ec53995_1717_1_1352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6965244) ec53995_1717_1_446 (ec53995_1717_1_1110 p)) (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_752 p) (ec53995_1717_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1351 p ((by decide +kernel))

private theorem ec53995_1717_1_1353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_639 ec53995_1717_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1334 p n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_1717_1_748 p n) (ec53995_1717_1_617 p n) (ec53995_1717_1_1199 p n))

private theorem ec53995_1717_1_1354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_904) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_904 Bool.false (nat_lit 99) (ec53995_1717_1_1343 p n)

private theorem ec53995_1717_1_1355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_738 p) ec53995_1717_1_506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_738 p) (Nat.add ec53995_1717_1_448 ec53995_1717_1_506) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_738 p) ec53995_1717_1_448 ec53995_1717_1_506 Bool.true Bool.false (ec53995_1717_1_1349 p)

private theorem ec53995_1717_1_1356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.mul (Nat.succ (nat_lit 31999)) ec53995_1717_1_974) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1144 p ec53995_1717_1_974 Bool.false (nat_lit 31999) (ec53995_1717_1_1345 p)

private theorem ec53995_1717_1_1357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.mul (Nat.succ (nat_lit 31999)) ec53995_1717_1_973) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1139 p ec53995_1717_1_973 Bool.false (nat_lit 31999) (ec53995_1717_1_1347 p)

private theorem ec53995_1717_1_1358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_458 p) (ec53995_1717_1_406 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_658 ec53995_1717_1_672) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1180 p n (ec53995_1717_1_458 p) (ec53995_1717_1_406 p) ec53995_1717_1_658 ec53995_1717_1_672 (ec53995_1717_1_1174 p n ec53995_1717_1_303 (ec53995_1717_1_458 p) (ec53995_1717_1_1032 p n) (ec53995_1717_1_1263 p n)) (ec53995_1717_1_1262 p n)

private theorem ec53995_1717_1_1359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_658 ec53995_1717_1_672) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1358 p n (ec53995_1717_1_433 p)

private theorem ec53995_1717_1_1360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_923) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_923 Bool.false (nat_lit 99) (ec53995_1717_1_1353 p n)

private theorem ec53995_1717_1_1361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_918 ec53995_1717_1_842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_918 ec53995_1717_1_842 Bool.false Bool.false (ec53995_1717_1_1354 p n)

private theorem ec53995_1717_1_1362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) ec53995_1717_1_834 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_979 ec53995_1717_1_834) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_979 ec53995_1717_1_834 Bool.false Bool.false (ec53995_1717_1_1356 p)

private theorem ec53995_1717_1_1363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) ec53995_1717_1_835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_978 ec53995_1717_1_835) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_978 ec53995_1717_1_835 Bool.false Bool.false (ec53995_1717_1_1357 p)

private theorem ec53995_1717_1_1364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_908 Bool.false (nat_lit 99) (ec53995_1717_1_1359 p n)

private theorem ec53995_1717_1_1365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_875 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_932 ec53995_1717_1_875) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_932 ec53995_1717_1_875 Bool.false Bool.true (ec53995_1717_1_1360 p n)

private theorem ec53995_1717_1_1366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_738 p) (Nat.add ec53995_1717_1_448 ec53995_1717_1_506) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1355 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_738 p) ec53995_1717_1_460 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_738 p) ec53995_1717_1_200 (ec53995_1717_1_96 p) ec53995_1717_1_248 ec53995_1717_1_278 (ec53995_1717_1_742 p ec53995_1717_1_31 ec53995_1717_1_200 ec53995_1717_1_239 (ec53995_1717_1_992 p)) (ec53995_1717_1_740 p ec53995_1717_1_42 (ec53995_1717_1_96 p) ec53995_1717_1_471 (ec53995_1717_1_732 p)) (ec53995_1717_1_1190 p)))

private theorem ec53995_1717_1_1367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LT.lt Real Real.instLT (ec53995_1717_1_505 p) (ec53995_1717_1_404 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_734 ec53995_1717_1_613) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1177 p n (ec53995_1717_1_505 p) (ec53995_1717_1_404 p) ec53995_1717_1_734 ec53995_1717_1_613 (ec53995_1717_1_1175 p n (ec53995_1717_1_470 p) ec53995_1717_1_716 (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53995_1717_1_1172 p n) (ec53995_1717_1_453 p) ec53995_1717_1_716 (ec53995_1717_1_1173 p n ec53995_1717_1_367 (ec53995_1717_1_453 p) (ec53995_1717_1_1112 p n) (ec53995_1717_1_1240 p n)))) (ec53995_1717_1_1173 p n ec53995_1717_1_183 (ec53995_1717_1_404 p) (ec53995_1717_1_968 p) (ec53995_1717_1_1265 p n))

private theorem ec53995_1717_1_1368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_940 ec53995_1717_1_898) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_940 ec53995_1717_1_898 Bool.false Bool.false (ec53995_1717_1_1139 p ec53995_1717_1_929 Bool.false (nat_lit 3199) (ec53995_1717_1_1137 p (ec53995_1717_1_440 p) (ec53995_1717_1_195 p) ec53995_1717_1_721 ec53995_1717_1_677 (ec53995_1717_1_1125 p ec53995_1717_1_399 (ec53995_1717_1_440 p) (ec53995_1717_1_1057 p) (ec53995_1717_1_1195 p)) (ec53995_1717_1_1135 p (ec53995_1717_1_99 p) ec53995_1717_1_662 (nat_lit 40) (ec53995_1717_1_1233 p)) (ec53995_1717_1_342 p))) (ec53995_1717_1_1139 p ec53995_1717_1_892 Bool.false (nat_lit 3199) (ec53995_1717_1_1142 p (ec53995_1717_1_164 p) (ec53995_1717_1_434 p) ec53995_1717_1_679 ec53995_1717_1_623 (ec53995_1717_1_1145 p (ec53995_1717_1_99 p) ec53995_1717_1_665 (nat_lit 50) (ec53995_1717_1_1125 p ec53995_1717_1_327 (ec53995_1717_1_99 p) (ec53995_1717_1_993 p) (ec53995_1717_1_1227 p))) (ec53995_1717_1_1129 p ec53995_1717_1_244 (ec53995_1717_1_434 p) ec53995_1717_1_864 (ec53995_1717_1_1239 p)) (ec53995_1717_1_341 p)))

private theorem ec53995_1717_1_1369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_562 ec53995_1717_1_838) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_562 ec53995_1717_1_838 Bool.true Bool.true (ec53995_1717_1_1105 p ec53995_1717_1_518 Bool.true (nat_lit 17594) (ec53995_1717_1_1106 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_1099 p)) (ec53995_1717_1_1096 p ec53995_1717_1_5 ec53995_1717_1_79 ec53995_1717_1_187 (ec53995_1717_1_1244 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_1717_1_1105 p ec53995_1717_1_823 Bool.true (nat_lit 254) (ec53995_1717_1_1106 p ec53995_1717_1_132 ec53995_1717_1_409 ec53995_1717_1_522 ec53995_1717_1_579 (ec53995_1717_1_1102 p ec53995_1717_1_79 ec53995_1717_1_494 (nat_lit 69) (ec53995_1717_1_1100 p ec53995_1717_1_5 ec53995_1717_1_79 ec53995_1717_1_187 (ec53995_1717_1_1244 p))) (ec53995_1717_1_1108 p ec53995_1717_1_401 ec53995_1717_1_546 (nat_lit 100) (ec53995_1717_1_1096 p ec53995_1717_1_95 ec53995_1717_1_401 ec53995_1717_1_533 (ec53995_1717_1_1235 p))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53995_1717_1_1370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_142 (ec53995_1717_1_156 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_185 (ec53995_1717_1_650 p) (Nat.add ec53995_1717_1_448 ec53995_1717_1_506) ec53995_1717_1_142 (ec53995_1717_1_156 p) ec53995_1717_1_229 (Nat.mul (nat_lit 256) ec53995_1717_1_297) (ec53995_1717_1_749 p ec53995_1717_1_79 ec53995_1717_1_196 (nat_lit 3519) (ec53995_1717_1_740 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1717_1_1037 p))) (ec53995_1717_1_751 p (ec53995_1717_1_96 p) ec53995_1717_1_297 (nat_lit 256) (ec53995_1717_1_742 p ec53995_1717_1_42 (ec53995_1717_1_96 p) ec53995_1717_1_471 (ec53995_1717_1_732 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_1717_1_1366 p)

private theorem ec53995_1717_1_1371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_910 ec53995_1717_1_922) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_910 ec53995_1717_1_922 Bool.false Bool.false (ec53995_1717_1_1139 p ec53995_1717_1_896 Bool.false (nat_lit 31999) (ec53995_1717_1_1146 p ec53995_1717_1_200 (ec53995_1717_1_96 p) ec53995_1717_1_632 ec53995_1717_1_678 (ec53995_1717_1_1125 p ec53995_1717_1_295 ec53995_1717_1_200 (ec53995_1717_1_977 p) (ec53995_1717_1_1232 p)) (ec53995_1717_1_1129 p ec53995_1717_1_350 (ec53995_1717_1_96 p) (ec53995_1717_1_1007 p) (ec53995_1717_1_1218 p)) (ec53995_1717_1_1190 p))) (ec53995_1717_1_1139 p ec53995_1717_1_907 Bool.false (nat_lit 31999) (ec53995_1717_1_1146 p (ec53995_1717_1_96 p) (ec53995_1717_1_99 p) ec53995_1717_1_682 ec53995_1717_1_662 (ec53995_1717_1_1125 p ec53995_1717_1_350 (ec53995_1717_1_96 p) (ec53995_1717_1_1007 p) (ec53995_1717_1_1218 p)) (ec53995_1717_1_1233 p) (ec53995_1717_1_1193 p)))

private theorem ec53995_1717_1_1372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_707 p) (Nat.add ec53995_1717_1_217 ec53995_1717_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_707 p) ec53995_1717_1_142 (ec53995_1717_1_156 p) ec53995_1717_1_217 ec53995_1717_1_328 (ec53995_1717_1_717 p ec53995_1717_1_79 ec53995_1717_1_171 (nat_lit 3519) (ec53995_1717_1_703 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1717_1_1034 p))) (ec53995_1717_1_723 p (ec53995_1717_1_96 p) ec53995_1717_1_278 (nat_lit 256) (ec53995_1717_1_709 p ec53995_1717_1_42 (ec53995_1717_1_96 p) (ec53995_1717_1_411 p) (ec53995_1717_1_706 p))) (ec53995_1717_1_1370 p)

private theorem ec53995_1717_1_1373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_921 ec53995_1717_1_1011) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_921 ec53995_1717_1_1011 Bool.false Bool.false (ec53995_1717_1_1105 p ec53995_1717_1_906 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1099 p) (ec53995_1717_1_440 p) (ec53995_1717_1_195 p) ec53995_1717_1_676 ec53995_1717_1_664 (ec53995_1717_1_1100 p ec53995_1717_1_368 (ec53995_1717_1_440 p) (ec53995_1717_1_1030 p) (ec53995_1717_1_1187 p)) (ec53995_1717_1_1108 p (ec53995_1717_1_99 p) ec53995_1717_1_637 (nat_lit 40) (ec53995_1717_1_1220 p)) (ec53995_1717_1_342 p))) (ec53995_1717_1_1297 p)

private theorem ec53995_1717_1_1374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_707 p) ec53995_1717_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_707 p) (Nat.add ec53995_1717_1_482 ec53995_1717_1_502) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_707 p) ec53995_1717_1_482 ec53995_1717_1_502 Bool.true Bool.false (ec53995_1717_1_1372 p)

private theorem ec53995_1717_1_1375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_707 p) (Nat.add ec53995_1717_1_482 ec53995_1717_1_502) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1374 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_707 p) ec53995_1717_1_463 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_707 p) (ec53995_1717_1_96 p) (ec53995_1717_1_99 p) ec53995_1717_1_297 ec53995_1717_1_251 (ec53995_1717_1_703 p ec53995_1717_1_42 (ec53995_1717_1_96 p) (ec53995_1717_1_411 p) (ec53995_1717_1_706 p)) (ec53995_1717_1_709 p ec53995_1717_1_31 (ec53995_1717_1_99 p) ec53995_1717_1_239 (ec53995_1717_1_987 p)) (ec53995_1717_1_1193 p)))

private theorem ec53995_1717_1_1376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_893 ec53995_1717_1_900) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_893 ec53995_1717_1_900 Bool.false Bool.false (ec53995_1717_1_1144 p ec53995_1717_1_883 Bool.false (nat_lit 31999) (ec53995_1717_1_1148 p ec53995_1717_1_200 (ec53995_1717_1_96 p) ec53995_1717_1_624 ec53995_1717_1_666 (ec53995_1717_1_1131 p ec53995_1717_1_228 ec53995_1717_1_200 ec53995_1717_1_869 (ec53995_1717_1_1237 p)) (ec53995_1717_1_1134 p ec53995_1717_1_337 (ec53995_1717_1_96 p) (ec53995_1717_1_982 p) (ec53995_1717_1_1226 p)) (ec53995_1717_1_1190 p))) (ec53995_1717_1_1144 p ec53995_1717_1_890 Bool.false (nat_lit 31999) (ec53995_1717_1_1148 p (ec53995_1717_1_96 p) (ec53995_1717_1_99 p) ec53995_1717_1_663 ec53995_1717_1_631 (ec53995_1717_1_1131 p ec53995_1717_1_337 (ec53995_1717_1_96 p) (ec53995_1717_1_982 p) (ec53995_1717_1_1226 p)) (ec53995_1717_1_1238 p) (ec53995_1717_1_1193 p)))

private theorem ec53995_1717_1_1377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_802 ec53995_1717_1_843) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_802 ec53995_1717_1_843 Bool.false Bool.false (ec53995_1717_1_1105 p ec53995_1717_1_792 Bool.false (nat_lit 7679) (ec53995_1717_1_1103 p ec53995_1717_1_401 ec53995_1717_1_37 ec53995_1717_1_554 ec53995_1717_1_450 (ec53995_1717_1_1242 p) (ec53995_1717_1_1096 p (nat_lit 1) ec53995_1717_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 280924)) (ec53995_1717_1_1246 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1717_1_1105 p ec53995_1717_1_836 Bool.false (nat_lit 1279) (ec53995_1717_1_1103 p ec53995_1717_1_80 ec53995_1717_1_36 ec53995_1717_1_601 ec53995_1717_1_514 (ec53995_1717_1_1102 p ec53995_1717_1_40 ec53995_1717_1_576 (nat_lit 6) (ec53995_1717_1_1100 p ec53995_1717_1_149 ec53995_1717_1_40 ec53995_1717_1_808 (ec53995_1717_1_1230 p))) (ec53995_1717_1_1096 p ec53995_1717_1_68 ec53995_1717_1_36 ec53995_1717_1_387 (ec53995_1717_1_1241 p)) ec53995_1717_1_129))

private theorem ec53995_1717_1_1378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1172 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_635 p n) ec53995_1717_1_428) (Nat.add ec53995_1717_1_641 ec53995_1717_1_616) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1179 p n (ec53995_1717_1_635 p n) ec53995_1717_1_428 ec53995_1717_1_641 ec53995_1717_1_616 (ec53995_1717_1_1173 p n ec53995_1717_1_216 (ec53995_1717_1_635 p n) (ec53995_1717_1_995 p) (ec53995_1717_1_1264 p n)) (ec53995_1717_1_1178 p n ec53995_1717_1_401 ec53995_1717_1_594 (nat_lit 1) (ec53995_1717_1_1173 p n ec53995_1717_1_97 ec53995_1717_1_401 (ec53995_1717_1_866 p) (ec53995_1717_1_1266 p n)))

private theorem ec53995_1717_1_1379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_142 (ec53995_1717_1_177 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_185 (ec53995_1717_1_626 p) ec53995_1717_1_777 ec53995_1717_1_142 (ec53995_1717_1_177 p) ec53995_1717_1_229 ec53995_1717_1_275 (ec53995_1717_1_723 p ec53995_1717_1_79 ec53995_1717_1_196 (nat_lit 3519) (ec53995_1717_1_709 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_1717_1_1034 p))) (ec53995_1717_1_717 p (ec53995_1717_1_99 p) ec53995_1717_1_248 (nat_lit 256) (ec53995_1717_1_703 p ec53995_1717_1_31 (ec53995_1717_1_99 p) ec53995_1717_1_239 (ec53995_1717_1_987 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_1717_1_1375 p)

private theorem ec53995_1717_1_1380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LT.lt Real Real.instLT ec53995_1717_1_139 (ec53995_1717_1_406 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_542 ec53995_1717_1_672) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1336 p n (ec53995_1717_1_1262 p n)

private theorem ec53995_1717_1_1381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_456 p) (ec53995_1717_1_404 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_625 ec53995_1717_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1176 p n (ec53995_1717_1_404 p) (ec53995_1717_1_456 p) ec53995_1717_1_625 ec53995_1717_1_568 (ec53995_1717_1_1174 p n ec53995_1717_1_183 (ec53995_1717_1_404 p) (ec53995_1717_1_968 p) (ec53995_1717_1_1265 p n)) (ec53995_1717_1_1173 p n ec53995_1717_1_55 (ec53995_1717_1_456 p) (ec53995_1717_1_692 p) (ec53995_1717_1_1267 p n))

private theorem ec53995_1717_1_1382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_625 ec53995_1717_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1381 p n (ec53995_1717_1_432 p)

private theorem ec53995_1717_1_1383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_586 ec53995_1717_1_852) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_586 ec53995_1717_1_852 Bool.true Bool.true (ec53995_1717_1_1144 p ec53995_1717_1_547 Bool.true (nat_lit 422210) (ec53995_1717_1_1141 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_1126 p)) (ec53995_1717_1_1134 p ec53995_1717_1_21 ec53995_1717_1_79 ec53995_1717_1_157 (ec53995_1717_1_1257 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_1717_1_1324 p)

private theorem ec53995_1717_1_1384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_585 ec53995_1717_1_850) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_585 ec53995_1717_1_850 Bool.true Bool.true (ec53995_1717_1_1139 p ec53995_1717_1_545 Bool.true (nat_lit 422210) (ec53995_1717_1_1147 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_1130 p)) (ec53995_1717_1_1129 p ec53995_1717_1_24 ec53995_1717_1_79 ec53995_1717_1_186 (ec53995_1717_1_1258 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_1717_1_1330 p)

private theorem ec53995_1717_1_1385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) (Nat.add ec53995_1717_1_225 ec53995_1717_1_286) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_815 p) ec53995_1717_1_142 (ec53995_1717_1_177 p) ec53995_1717_1_225 ec53995_1717_1_286 (ec53995_1717_1_829 p ec53995_1717_1_79 ec53995_1717_1_184 (nat_lit 3519) (ec53995_1717_1_817 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 605024)) (ec53995_1717_1_1067 p))) (ec53995_1717_1_828 p (ec53995_1717_1_99 p) ec53995_1717_1_227 (nat_lit 256) (ec53995_1717_1_820 p ec53995_1717_1_8 (ec53995_1717_1_99 p) ec53995_1717_1_213 (ec53995_1717_1_1019 p))) (ec53995_1717_1_1379 p)

private theorem ec53995_1717_1_1386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) (Nat.add ec53995_1717_1_253 ec53995_1717_1_306) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_825 p) ec53995_1717_1_142 (ec53995_1717_1_177 p) ec53995_1717_1_253 ec53995_1717_1_306 (ec53995_1717_1_831 p ec53995_1717_1_79 ec53995_1717_1_192 (nat_lit 3519) (ec53995_1717_1_814 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 454024)) (ec53995_1717_1_1068 p))) (ec53995_1717_1_827 p (ec53995_1717_1_99 p) ec53995_1717_1_236 (nat_lit 256) (ec53995_1717_1_816 p ec53995_1717_1_7 (ec53995_1717_1_99 p) ec53995_1717_1_218 (ec53995_1717_1_1020 p))) (ec53995_1717_1_1379 p)

private theorem ec53995_1717_1_1387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) (Nat.mul (Nat.succ (nat_lit 39)) ec53995_1717_1_457) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_832 p ec53995_1717_1_457 Bool.true (nat_lit 39) (ec53995_1717_1_1385 p)

private theorem ec53995_1717_1_1388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) (Nat.mul (Nat.succ (nat_lit 29)) ec53995_1717_1_444) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_833 p ec53995_1717_1_444 Bool.true (nat_lit 29) (ec53995_1717_1_1386 p)

private theorem ec53995_1717_1_1389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) ec53995_1717_1_528 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) (Nat.add ec53995_1717_1_504 ec53995_1717_1_528) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_825 p) ec53995_1717_1_504 ec53995_1717_1_528 Bool.true Bool.false (ec53995_1717_1_1388 p)

private theorem ec53995_1717_1_1390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) ec53995_1717_1_529 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) (Nat.add ec53995_1717_1_503 ec53995_1717_1_529) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_815 p) ec53995_1717_1_503 ec53995_1717_1_529 Bool.true Bool.false (ec53995_1717_1_1387 p)

private theorem ec53995_1717_1_1391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_853) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_853 Bool.false (nat_lit 99) (ec53995_1717_1_1382 p n)

private theorem ec53995_1717_1_1392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_919 ec53995_1717_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_919 ec53995_1717_1_1031 Bool.false Bool.false (ec53995_1717_1_1144 p ec53995_1717_1_903 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1126 p) (ec53995_1717_1_437 p) (ec53995_1717_1_168 p) ec53995_1717_1_674 ec53995_1717_1_653 (ec53995_1717_1_1131 p ec53995_1717_1_361 (ec53995_1717_1_437 p) (ec53995_1717_1_997 p) (ec53995_1717_1_1217 p)) (ec53995_1717_1_1136 p (ec53995_1717_1_99 p) ec53995_1717_1_631 (nat_lit 30) (ec53995_1717_1_1238 p)) (ec53995_1717_1_343 p))) (ec53995_1717_1_1318 p)

private theorem ec53995_1717_1_1393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_1717_1_499 p)) (ec53995_1717_1_501 ec53995_1717_1_351) → ∀ (n_1 : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (Nat.add (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) (Nat.mul (Nat.succ n_1) (Nat.add (ec53995_1717_1_501 ec53995_1717_1_351) (Nat.add ec53995_1717_1_641 ec53995_1717_1_616))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_822 p n) (ec53995_1717_1_499 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) (ec53995_1717_1_822 p n) (ec53995_1717_1_499 p) (Nat.add ec53995_1717_1_641 ec53995_1717_1_616) (ec53995_1717_1_501 ec53995_1717_1_351) (ec53995_1717_1_1378 p n)

private theorem ec53995_1717_1_1394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_825 p) (Nat.add ec53995_1717_1_504 ec53995_1717_1_528) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1389 p (ec53995_1717_1_833 p ec53995_1717_1_490 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_825 p) (ec53995_1717_1_168 p) (ec53995_1717_1_437 p) ec53995_1717_1_292 ec53995_1717_1_299 (ec53995_1717_1_831 p (ec53995_1717_1_99 p) ec53995_1717_1_243 (nat_lit 30) (ec53995_1717_1_814 p ec53995_1717_1_7 (ec53995_1717_1_99 p) ec53995_1717_1_218 (ec53995_1717_1_1020 p))) (ec53995_1717_1_816 p ec53995_1717_1_50 (ec53995_1717_1_437 p) (ec53995_1717_1_407 p) (ec53995_1717_1_824 p)) (ec53995_1717_1_343 p)))

private theorem ec53995_1717_1_1395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_815 p) (Nat.add ec53995_1717_1_503 ec53995_1717_1_529) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1390 p (ec53995_1717_1_832 p ec53995_1717_1_484 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1717_1_815 p) (ec53995_1717_1_195 p) (ec53995_1717_1_440 p) ec53995_1717_1_266 ec53995_1717_1_284 (ec53995_1717_1_829 p (ec53995_1717_1_99 p) ec53995_1717_1_255 (nat_lit 40) (ec53995_1717_1_817 p ec53995_1717_1_8 (ec53995_1717_1_99 p) ec53995_1717_1_213 (ec53995_1717_1_1019 p))) (ec53995_1717_1_820 p ec53995_1717_1_54 (ec53995_1717_1_440 p) (ec53995_1717_1_412 p) (ec53995_1717_1_819 p)) (ec53995_1717_1_342 p)))

private theorem ec53995_1717_1_1396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_945 ec53995_1717_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_945 ec53995_1717_1_1021 Bool.false Bool.false (ec53995_1717_1_1139 p ec53995_1717_1_933 Bool.false (nat_lit 3199) (ec53995_1717_1_1137 p (ec53995_1717_1_491 p) (ec53995_1717_1_440 p) ec53995_1717_1_701 ec53995_1717_1_722 (ec53995_1717_1_1125 p ec53995_1717_1_374 (ec53995_1717_1_491 p) (ec53995_1717_1_1029 p) (ec53995_1717_1_1207 p)) (ec53995_1717_1_1129 p ec53995_1717_1_399 (ec53995_1717_1_440 p) (ec53995_1717_1_1057 p) (ec53995_1717_1_1195 p)) (ec53995_1717_1_435 p))) (ec53995_1717_1_1368 p)

private theorem ec53995_1717_1_1397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1014 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_861 ec53995_1717_1_1014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_861 ec53995_1717_1_1014 Bool.false Bool.true (ec53995_1717_1_1391 p n)

private theorem ec53995_1717_1_1398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec53995_1717_1_500 p) (ec53995_1717_1_473 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_559 ec53995_1717_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1298 p n (ec53995_1717_1_1174 p n ec53995_1717_1_55 (ec53995_1717_1_456 p) (ec53995_1717_1_692 p) (ec53995_1717_1_1267 p n))

private theorem ec53995_1717_1_1399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_559 ec53995_1717_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1398 p n (ec53995_1717_1_465 p)

private theorem ec53995_1717_1_1400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_146 (ec53995_1717_1_467 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 605024) ec53995_1717_1_101 (ec53995_1717_1_766 p) (Nat.add ec53995_1717_1_503 ec53995_1717_1_529) ec53995_1717_1_146 (ec53995_1717_1_467 p) (Nat.mul (nat_lit 17595) ec53995_1717_1_190) (Nat.mul (nat_lit 32) ec53995_1717_1_304) (ec53995_1717_1_828 p ec53995_1717_1_79 ec53995_1717_1_190 (nat_lit 17595) (ec53995_1717_1_820 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 605024)) (ec53995_1717_1_1067 p))) (ec53995_1717_1_829 p (ec53995_1717_1_440 p) ec53995_1717_1_304 (nat_lit 32) (ec53995_1717_1_817 p ec53995_1717_1_54 (ec53995_1717_1_440 p) (ec53995_1717_1_412 p) (ec53995_1717_1_819 p))) (nat_lit 7) ((by decide +kernel)) (ec53995_1717_1_1395 p)

private theorem ec53995_1717_1_1401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_124 (ec53995_1717_1_472 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 454024) ec53995_1717_1_98 (ec53995_1717_1_765 p) (Nat.add ec53995_1717_1_504 ec53995_1717_1_528) ec53995_1717_1_124 (ec53995_1717_1_472 p) (Nat.mul (nat_lit 52785) ec53995_1717_1_159) (Nat.mul (nat_lit 128) ec53995_1717_1_287) (ec53995_1717_1_827 p ec53995_1717_1_79 ec53995_1717_1_159 (nat_lit 52785) (ec53995_1717_1_816 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 454024)) (ec53995_1717_1_1068 p))) (ec53995_1717_1_831 p (ec53995_1717_1_437 p) ec53995_1717_1_287 (nat_lit 128) (ec53995_1717_1_814 p ec53995_1717_1_50 (ec53995_1717_1_437 p) (ec53995_1717_1_407 p) (ec53995_1717_1_824 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_1717_1_1394 p)

private theorem ec53995_1717_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_837) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_837 Bool.false (nat_lit 99) (ec53995_1717_1_1399 p n)

private theorem ec53995_1717_1_1403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LT.lt Real Real.instLT ec53995_1717_1_409 ec53995_1717_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_618 ec53995_1717_1_556) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1275 p n (ec53995_1717_1_1312 p n)

private theorem ec53995_1717_1_1404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_618 ec53995_1717_1_556) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1403 p n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53995_1717_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) (Nat.add ec53995_1717_1_230 ec53995_1717_1_322) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_879 p ec53995_1717_1_146 (ec53995_1717_1_467 p) ec53995_1717_1_230 ec53995_1717_1_322 (ec53995_1717_1_884 p ec53995_1717_1_79 ec53995_1717_1_165 (nat_lit 17595) (ec53995_1717_1_874 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4620812416)) (ec53995_1717_1_1121 p))) (ec53995_1717_1_888 p (ec53995_1717_1_440 p) ec53995_1717_1_268 (nat_lit 32) (ec53995_1717_1_876 p ec53995_1717_1_67 (ec53995_1717_1_440 p) (ec53995_1717_1_630 p) (ec53995_1717_1_873 p))) (ec53995_1717_1_1400 p)

private theorem ec53995_1717_1_1406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec53995_1717_1_483) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_881 p ec53995_1717_1_483 Bool.true (nat_lit 65535) (ec53995_1717_1_1405 p)

private theorem ec53995_1717_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) ec53995_1717_1_671 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) (Nat.add ec53995_1717_1_530 ec53995_1717_1_671) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_871 p) ec53995_1717_1_530 ec53995_1717_1_671 Bool.true Bool.true (ec53995_1717_1_1406 p)

private theorem ec53995_1717_1_1408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.add ec53995_1717_1_291 ec53995_1717_1_381) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_957 p ec53995_1717_1_124 (ec53995_1717_1_472 p) ec53995_1717_1_291 ec53995_1717_1_381 (ec53995_1717_1_954 p ec53995_1717_1_79 ec53995_1717_1_223 (nat_lit 52785) (ec53995_1717_1_944 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2449320)) (ec53995_1717_1_1169 p))) (ec53995_1717_1_953 p (ec53995_1717_1_437 p) ec53995_1717_1_348 (nat_lit 128) (ec53995_1717_1_951 p ec53995_1717_1_113 (ec53995_1717_1_437 p) ec53995_1717_1_757 (ec53995_1717_1_949 p))) (ec53995_1717_1_1401 p)

private theorem ec53995_1717_1_1409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.mul (Nat.succ (nat_lit 9)) ec53995_1717_1_574) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_955 p ec53995_1717_1_574 Bool.true (nat_lit 9) (ec53995_1717_1_1408 p)

private theorem ec53995_1717_1_1410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_847 ec53995_1717_1_916) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_847 ec53995_1717_1_916 Bool.true Bool.false (ec53995_1717_1_1404 p n)

private theorem ec53995_1717_1_1411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) ec53995_1717_1_340 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.add ec53995_1717_1_608 ec53995_1717_1_340) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_956 p ec53995_1717_1_608 ec53995_1717_1_340 Bool.true Bool.true (ec53995_1717_1_1409 p)

private theorem ec53995_1717_1_1412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.add ec53995_1717_1_608 ec53995_1717_1_340) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1411 p (ec53995_1717_1_955 p ec53995_1717_1_302 Bool.true (nat_lit 470505) (ec53995_1717_1_957 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_950 p)) (ec53995_1717_1_1184 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_1717_1_1413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_871 p) (Nat.add ec53995_1717_1_530 ec53995_1717_1_671) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1407 p (ec53995_1717_1_881 p ec53995_1717_1_636 Bool.true (nat_lit 31) (ec53995_1717_1_879 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_1717_1_440 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_405 p) ec53995_1717_1_123) ec53995_1717_1_315 ec53995_1717_1_415 (ec53995_1717_1_884 p (ec53995_1717_1_440 p) ec53995_1717_1_282 (nat_lit 65536) (ec53995_1717_1_874 p ec53995_1717_1_67 (ec53995_1717_1_440 p) (ec53995_1717_1_630 p) (ec53995_1717_1_873 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_871 p) (ec53995_1717_1_405 p) ec53995_1717_1_123 ec53995_1717_1_210 ec53995_1717_1_219 (ec53995_1717_1_876 p ec53995_1717_1_29 (ec53995_1717_1_405 p) ec53995_1717_1_206 (ec53995_1717_1_1047 p)) (ec53995_1717_1_941 p (nat_lit 1048576) (ec53995_1717_1_1157 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53995_1717_1_405 p)).2.1 (ec53995_1717_1_82 p ec53995_1717_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1)))

private theorem ec53995_1717_1_1414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_854 ec53995_1717_1_960) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_854 ec53995_1717_1_960 Bool.false Bool.true (ec53995_1717_1_1105 p ec53995_1717_1_846 Bool.false (nat_lit 29) (ec53995_1717_1_1104 p ec53995_1717_1_425 ec53995_1717_1_77 ec53995_1717_1_580 ec53995_1717_1_604 (ec53995_1717_1_1102 p ec53995_1717_1_401 ec53995_1717_1_554 (nat_lit 594) (ec53995_1717_1_1242 p)) (ec53995_1717_1_1108 p ec53995_1717_1_40 ec53995_1717_1_577 (nat_lit 256) (ec53995_1717_1_1096 p ec53995_1717_1_149 ec53995_1717_1_40 ec53995_1717_1_808 (ec53995_1717_1_1230 p))) ec53995_1717_1_265)) (ec53995_1717_1_1369 p)

private theorem ec53995_1717_1_1415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) ec53995_1717_1_1064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_1015 ec53995_1717_1_1064) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_1015 ec53995_1717_1_1064 Bool.true Bool.false (ec53995_1717_1_1414 p)

private theorem ec53995_1717_1_1416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_127 (ec53995_1717_1_405 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4620812416) ec53995_1717_1_102 (ec53995_1717_1_844 p) (Nat.add ec53995_1717_1_530 ec53995_1717_1_671) ec53995_1717_1_127 (ec53995_1717_1_405 p) (Nat.mul (nat_lit 34985984) ec53995_1717_1_148) (ec53995_1717_1_144 ec53995_1717_1_29) (ec53995_1717_1_941 p (nat_lit 34985984) (ec53995_1717_1_1157 p)) (ec53995_1717_1_874 p ec53995_1717_1_29 (ec53995_1717_1_405 p) ec53995_1717_1_206 (ec53995_1717_1_1047 p)) (nat_lit 31) ((by decide +kernel)) (ec53995_1717_1_1413 p)

private theorem ec53995_1717_1_1417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n n_1 : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (Nat.add (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) (Nat.mul (Nat.succ n_1) (Nat.add (ec53995_1717_1_501 ec53995_1717_1_351) (Nat.add ec53995_1717_1_641 ec53995_1717_1_616))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_822 p n) (ec53995_1717_1_499 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1393 p n (ec53995_1717_1_1174 p n ec53995_1717_1_351 (ec53995_1717_1_499 p) (ec53995_1717_1_1069 p n) (ec53995_1717_1_1249 p n))

private theorem ec53995_1717_1_1418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (Nat.add (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (ec53995_1717_1_501 ec53995_1717_1_351) (Nat.add ec53995_1717_1_641 ec53995_1717_1_616))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_822 p n) (ec53995_1717_1_499 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1417 p n (nat_lit 99)

private theorem ec53995_1717_1_1419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) Bool.true → @LT.lt Real Real.instLT (ec53995_1717_1_822 p n) (ec53995_1717_1_499 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1418 p n ((by decide +kernel))

private theorem ec53995_1717_1_1420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_979 ec53995_1717_1_834) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1362 p (ec53995_1717_1_1314 p)

private theorem ec53995_1717_1_1421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_886 p) (Nat.add ec53995_1717_1_237 ec53995_1717_1_269) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_886 p) ec53995_1717_1_127 (ec53995_1717_1_405 p) ec53995_1717_1_237 ec53995_1717_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_886 p) ec53995_1717_1_79 ec53995_1717_1_154 (nat_lit 34985984) (ec53995_1717_1_885 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139943944)) (ec53995_1717_1_1150 p))) (ec53995_1717_1_887 p ec53995_1717_1_53 (ec53995_1717_1_405 p) (ec53995_1717_1_670 p) (ec53995_1717_1_878 p)) (ec53995_1717_1_1416 p)

private theorem ec53995_1717_1_1422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_978 ec53995_1717_1_835) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1363 p (ec53995_1717_1_1317 p)

private theorem ec53995_1717_1_1423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_886 p) ec53995_1717_1_461 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_886 p) (Nat.add ec53995_1717_1_459 ec53995_1717_1_461) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_886 p) ec53995_1717_1_459 ec53995_1717_1_461 Bool.true Bool.false (ec53995_1717_1_1421 p)

private theorem ec53995_1717_1_1424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_886 p) (Nat.add ec53995_1717_1_459 ec53995_1717_1_461) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1423 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_886 p) (ec53995_1717_1_453 p) (ec53995_1717_1_420 p) ec53995_1717_1_209 ec53995_1717_1_267 (ec53995_1717_1_885 p ec53995_1717_1_27 (ec53995_1717_1_453 p) ec53995_1717_1_207 (ec53995_1717_1_1048 p)) (ec53995_1717_1_885 p ec53995_1717_1_53 (ec53995_1717_1_405 p) (ec53995_1717_1_670 p) (ec53995_1717_1_878 p)) (ec53995_1717_1_431 p))

private theorem ec53995_1717_1_1425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_950 p) (Nat.add ec53995_1717_1_762 ec53995_1717_1_761) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_956 p ec53995_1717_1_762 ec53995_1717_1_761 Bool.true Bool.true (ec53995_1717_1_956 p ec53995_1717_1_362 ec53995_1717_1_584 Bool.false Bool.true (ec53995_1717_1_955 p ec53995_1717_1_325 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_950 p) ec53995_1717_1_145 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_293 (nat_lit 0) (ec53995_1717_1_944 p ec53995_1717_1_2 ec53995_1717_1_145 ec53995_1717_1_257 (ec53995_1717_1_1156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_1717_1_950 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53995_1717_1_145 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec53995_1717_1_955 p ec53995_1717_1_534 Bool.true (nat_lit 8191) (ec53995_1717_1_957 p ec53995_1717_1_419 ec53995_1717_1_143 ec53995_1717_1_352 ec53995_1717_1_271 (ec53995_1717_1_954 p ec53995_1717_1_401 ec53995_1717_1_335 (nat_lit 10) (ec53995_1717_1_944 p ec53995_1717_1_51 ec53995_1717_1_401 ec53995_1717_1_443 (ec53995_1717_1_1073 p))) (ec53995_1717_1_953 p ec53995_1717_1_79 ec53995_1717_1_246 (nat_lit 7) (ec53995_1717_1_1184 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53995_1717_1_66 ec53995_1717_1_609 (Nat.add ec53995_1717_1_233 ec53995_1717_1_180) ec53995_1717_1_419 ec53995_1717_1_143 (Nat.mul (nat_lit 10) ec53995_1717_1_193) (Nat.mul (nat_lit 7) ec53995_1717_1_111) (ec53995_1717_1_696 ec53995_1717_1_401 ec53995_1717_1_193 (nat_lit 10) (ec53995_1717_1_684 ec53995_1717_1_35 ec53995_1717_1_401 ec53995_1717_1_208 ec53995_1717_1_685)) (ec53995_1717_1_693 ec53995_1717_1_79 ec53995_1717_1_111 (nat_lit 7) (ec53995_1717_1_687 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_1717_1_983)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1717_1_689 ec53995_1717_1_409 ec53995_1717_1_135 ec53995_1717_1_233 ec53995_1717_1_180 (ec53995_1717_1_693 ec53995_1717_1_401 ec53995_1717_1_155 (nat_lit 100) (ec53995_1717_1_687 ec53995_1717_1_35 ec53995_1717_1_401 ec53995_1717_1_208 ec53995_1717_1_685)) (ec53995_1717_1_696 ec53995_1717_1_79 ec53995_1717_1_110 (nat_lit 70) (ec53995_1717_1_684 (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_1717_1_983)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec53995_1717_1_1412 p)

private theorem ec53995_1717_1_1426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_856 ec53995_1717_1_1016) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1310 p (ec53995_1717_1_1371 p)

private theorem ec53995_1717_1_1427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_1717_1_453 p) ec53995_1717_1_173 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 139943944) ec53995_1717_1_105 (ec53995_1717_1_851 p) (Nat.add ec53995_1717_1_459 ec53995_1717_1_461) (ec53995_1717_1_453 p) ec53995_1717_1_173 (ec53995_1717_1_117 ec53995_1717_1_27) ec53995_1717_1_226 (ec53995_1717_1_887 p ec53995_1717_1_27 (ec53995_1717_1_453 p) ec53995_1717_1_207 (ec53995_1717_1_1048 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53995_1717_1_886 p) ec53995_1717_1_127 ec53995_1717_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1717_1_886 p) ec53995_1717_1_79 ec53995_1717_1_197 (nat_lit 34985984) (ec53995_1717_1_887 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139943944)) (ec53995_1717_1_1150 p)))) (nat_lit 0) ((by decide +kernel)) (ec53995_1717_1_1424 p)

private theorem ec53995_1717_1_1428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_731 p) (Nat.add ec53995_1717_1_147 ec53995_1717_1_163) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_743 p (ec53995_1717_1_453 p) ec53995_1717_1_173 ec53995_1717_1_147 ec53995_1717_1_163 (ec53995_1717_1_727 p ec53995_1717_1_33 (ec53995_1717_1_453 p) ec53995_1717_1_240 (ec53995_1717_1_728 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1717_1_731 p) ec53995_1717_1_79 ec53995_1717_1_115 (nat_lit 34985984) (ec53995_1717_1_727 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139943940)) (ec53995_1717_1_991 p))) (ec53995_1717_1_1427 p)

private theorem ec53995_1717_1_1429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_731 p) ec53995_1717_1_262 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_731 p) (Nat.add ec53995_1717_1_376 ec53995_1717_1_262) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1717_1_731 p) ec53995_1717_1_376 ec53995_1717_1_262 Bool.true Bool.true (ec53995_1717_1_1428 p)

private theorem ec53995_1717_1_1430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_731 p) (Nat.add ec53995_1717_1_376 ec53995_1717_1_262) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1429 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1717_1_731 p) ec53995_1717_1_188 Bool.true (nat_lit 34985983) (ec53995_1717_1_743 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_731 p)) (ec53995_1717_1_730 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 139943940)) (ec53995_1717_1_991 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_1717_1_1431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_470 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 139943940) ec53995_1717_1_69 (ec53995_1717_1_669 p) (Nat.add ec53995_1717_1_376 ec53995_1717_1_262) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_470 p) (nat_lit 0) ec53995_1717_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_1717_1_731 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53995_1717_1_731 p) (ec53995_1717_1_453 p) ec53995_1717_1_158 (ec53995_1717_1_730 p ec53995_1717_1_33 (ec53995_1717_1_453 p) ec53995_1717_1_240 (ec53995_1717_1_728 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_1717_1_1430 p)

private theorem ec53995_1717_1_1432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec53995_1717_1_453 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_1717_1_406 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_1717_1_453 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec53995_1717_1_406 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 8) (ec53995_1717_1_453 p) (ec53995_1717_1_406 p) (ec53995_1717_1_1431 p)

private theorem ec53995_1717_1_1433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_855 ec53995_1717_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1305 p (ec53995_1717_1_1376 p)

private theorem ec53995_1717_1_1434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_566 (ec53995_1717_1_437 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2449320) ec53995_1717_1_172 (ec53995_1717_1_905 p) (Nat.add ec53995_1717_1_762 ec53995_1717_1_761) ec53995_1717_1_566 (ec53995_1717_1_437 p) (Nat.add ec53995_1717_1_294 ec53995_1717_1_356) (ec53995_1717_1_201 ec53995_1717_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_950 p) ec53995_1717_1_145 ec53995_1717_1_429 ec53995_1717_1_294 ec53995_1717_1_356 (ec53995_1717_1_951 p ec53995_1717_1_2 ec53995_1717_1_145 ec53995_1717_1_257 (ec53995_1717_1_1156 p)) (ec53995_1717_1_953 p ec53995_1717_1_401 ec53995_1717_1_333 (nat_lit 64) (ec53995_1717_1_951 p ec53995_1717_1_51 ec53995_1717_1_401 ec53995_1717_1_443 (ec53995_1717_1_1073 p)))) (ec53995_1717_1_944 p ec53995_1717_1_113 (ec53995_1717_1_437 p) ec53995_1717_1_757 (ec53995_1717_1_949 p)) (nat_lit 1279) ((by decide +kernel)) (ec53995_1717_1_1425 p)

private theorem ec53995_1717_1_1435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_1717_1_729 p) (ec53995_1717_1_491 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_470 p) (ec53995_1717_1_436 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_470 p) (ec53995_1717_1_436 p)) (ec53995_1717_1_491 p) (ec53995_1717_1_729 p) (ec53995_1717_1_1432 p)

private theorem ec53995_1717_1_1436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_966 ec53995_1717_1_988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1308 p (ec53995_1717_1_1377 p)

private theorem ec53995_1717_1_1437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) ec53995_1717_1_1061 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_1056 ec53995_1717_1_1061) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_1056 ec53995_1717_1_1061 Bool.false Bool.false (ec53995_1717_1_1436 p)

private theorem ec53995_1717_1_1438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_406 p) ec53995_1717_1_139 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_406 p) ec53995_1717_1_139) (ec53995_1717_1_437 p) ec53995_1717_1_566 (ec53995_1717_1_43 (nat_lit 64) (ec53995_1717_1_406 p) ec53995_1717_1_79 ((ec53995_1717_1_338 p).1 (ec53995_1717_1_1192 p))) (ec53995_1717_1_1434 p)

private theorem ec53995_1717_1_1439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_1717_1_139 (ec53995_1717_1_406 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1717_1_406 p) ec53995_1717_1_139 (ec53995_1717_1_1438 p)

private theorem ec53995_1717_1_1440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_867 ec53995_1717_1_964) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1306 p (ec53995_1717_1_1383 p)

private theorem ec53995_1717_1_1441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_865 ec53995_1717_1_963) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1309 p (ec53995_1717_1_1384 p)

private theorem ec53995_1717_1_1442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) ec53995_1717_1_1080 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_1026 ec53995_1717_1_1080) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_1026 ec53995_1717_1_1080 Bool.true Bool.false (ec53995_1717_1_1440 p)

private theorem ec53995_1717_1_1443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) ec53995_1717_1_1074 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_1025 ec53995_1717_1_1074) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_1025 ec53995_1717_1_1074 Bool.true Bool.false (ec53995_1717_1_1441 p)

private theorem ec53995_1717_1_1444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_930 ec53995_1717_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_930 ec53995_1717_1_1023 Bool.false Bool.false (ec53995_1717_1_1139 p ec53995_1717_1_924 Bool.false (nat_lit 31999) (ec53995_1717_1_1142 p ec53995_1717_1_38 ec53995_1717_1_200 ec53995_1717_1_735 ec53995_1717_1_642 (ec53995_1717_1_1125 p ec53995_1717_1_426 ec53995_1717_1_38 (ec53995_1717_1_1087 p) (ec53995_1717_1_1127 p)) (ec53995_1717_1_1129 p ec53995_1717_1_295 ec53995_1717_1_200 (ec53995_1717_1_977 p) (ec53995_1717_1_1232 p)) ec53995_1717_1_379)) (ec53995_1717_1_1422 p)

private theorem ec53995_1717_1_1445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_928 ec53995_1717_1_1022) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_928 ec53995_1717_1_1022 Bool.false Bool.false (ec53995_1717_1_1144 p ec53995_1717_1_914 Bool.false (nat_lit 31999) (ec53995_1717_1_1143 p ec53995_1717_1_38 ec53995_1717_1_200 ec53995_1717_1_741 ec53995_1717_1_615 (ec53995_1717_1_1131 p ec53995_1717_1_418 ec53995_1717_1_38 (ec53995_1717_1_1088 p) (ec53995_1717_1_1132 p)) (ec53995_1717_1_1134 p ec53995_1717_1_228 ec53995_1717_1_200 ec53995_1717_1_869 (ec53995_1717_1_1237 p)) ec53995_1717_1_379)) (ec53995_1717_1_1420 p)

private theorem ec53995_1717_1_1446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) ec53995_1717_1_1060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_1072 ec53995_1717_1_1060) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_1072 ec53995_1717_1_1060 Bool.false Bool.false (ec53995_1717_1_1444 p)

private theorem ec53995_1717_1_1447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) ec53995_1717_1_1058 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_1070 ec53995_1717_1_1058) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_1070 ec53995_1717_1_1058 Bool.false Bool.false (ec53995_1717_1_1445 p)

private theorem ec53995_1717_1_1448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_918 ec53995_1717_1_842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1361 p n (ec53995_1717_1_1402 p n)

private theorem ec53995_1717_1_1449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_847 ec53995_1717_1_916) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1410 p n (ec53995_1717_1_1364 p n)

private theorem ec53995_1717_1_1450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_397 ec53995_1717_1_408) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1081 p ec53995_1717_1_139 (ec53995_1717_1_406 p) ec53995_1717_1_397 ec53995_1717_1_408 (ec53995_1717_1_1082 p ec53995_1717_1_79 ec53995_1717_1_369 (nat_lit 18446744073709551616) (ec53995_1717_1_1076 p (nat_lit 1) ec53995_1717_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481681381252703811823208400)) (ec53995_1717_1_1234 p))) (ec53995_1717_1_1077 p ec53995_1717_1_62 (ec53995_1717_1_406 p) (ec53995_1717_1_686 p) (ec53995_1717_1_1223 p)) (ec53995_1717_1_1439 p)

private theorem ec53995_1717_1_1451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.mul (Nat.succ (nat_lit 6527999)) ec53995_1717_1_698) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1084 p ec53995_1717_1_698 Bool.true (nat_lit 6527999) (ec53995_1717_1_1450 p)

private theorem ec53995_1717_1_1452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) ec53995_1717_1_985 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_724 ec53995_1717_1_985) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1083 p ec53995_1717_1_724 ec53995_1717_1_985 Bool.true Bool.true (ec53995_1717_1_1451 p)

private theorem ec53995_1717_1_1453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_1015 ec53995_1717_1_1064) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1415 p (ec53995_1717_1_1373 p)

private theorem ec53995_1717_1_1454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) ec53995_1717_1_1165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1099 p) (Nat.add ec53995_1717_1_1158 ec53995_1717_1_1165) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1107 p ec53995_1717_1_1158 ec53995_1717_1_1165 Bool.true Bool.false (ec53995_1717_1_1453 p)

private theorem ec53995_1717_1_1455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_947 ec53995_1717_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1335 p n (ec53995_1717_1_1448 p n)

private theorem ec53995_1717_1_1456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_542 ec53995_1717_1_672) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1380 p n (ec53995_1717_1_1439 p)

private theorem ec53995_1717_1_1457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 6527899)) ec53995_1717_1_862) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_862 Bool.true (nat_lit 6527899) (ec53995_1717_1_1456 p n)

private theorem ec53995_1717_1_1458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_583 ec53995_1717_1_1002) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1348 p n (ec53995_1717_1_1449 p n)

private theorem ec53995_1717_1_1459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_1026 ec53995_1717_1_1080) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1442 p (ec53995_1717_1_1392 p)

private theorem ec53995_1717_1_1460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_1033 ec53995_1717_1_1062) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_1033 ec53995_1717_1_1062 Bool.true Bool.false (ec53995_1717_1_1458 p n)

private theorem ec53995_1717_1_1461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_1025 ec53995_1717_1_1074) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1443 p (ec53995_1717_1_1396 p)

private theorem ec53995_1717_1_1462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) ec53995_1717_1_1166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1138 p ec53995_1717_1_1163 ec53995_1717_1_1166 Bool.true Bool.false (ec53995_1717_1_1459 p)

private theorem ec53995_1717_1_1463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) ec53995_1717_1_1167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1149 p ec53995_1717_1_1162 ec53995_1717_1_1167 Bool.true Bool.false (ec53995_1717_1_1461 p)

private theorem ec53995_1717_1_1464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_1072 ec53995_1717_1_1060) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1446 p (ec53995_1717_1_1426 p)

private theorem ec53995_1717_1_1465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_1070 ec53995_1717_1_1058) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1447 p (ec53995_1717_1_1433 p)

private theorem ec53995_1717_1_1466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_932 ec53995_1717_1_875) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1365 p n (ec53995_1717_1_1457 p n)

private theorem ec53995_1717_1_1467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_861 ec53995_1717_1_1014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1397 p n (ec53995_1717_1_1466 p n)

private theorem ec53995_1717_1_1468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1160 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_1059 ec53995_1717_1_1160) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_1059 ec53995_1717_1_1160 Bool.true Bool.true (ec53995_1717_1_1467 p n)

private theorem ec53995_1717_1_1469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_1033 ec53995_1717_1_1062) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1460 p n (ec53995_1717_1_1455 p n)

private theorem ec53995_1717_1_1470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_1185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_1161 ec53995_1717_1_1185) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_1161 ec53995_1717_1_1185 Bool.true Bool.true (ec53995_1717_1_1469 p n)

private theorem ec53995_1717_1_1471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53995_1717_1_478 p) (ec53995_1717_1_468 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53995_1717_1_478 p) (ec53995_1717_1_468 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 280924) ec53995_1717_1_416 (ec53995_1717_1_1066 p) (Nat.add ec53995_1717_1_1158 ec53995_1717_1_1165) (ec53995_1717_1_1454 p (ec53995_1717_1_1437 p (ec53995_1717_1_1107 p ec53995_1717_1_894 ec53995_1717_1_1010 Bool.false Bool.false (ec53995_1717_1_1105 p ec53995_1717_1_882 Bool.false (nat_lit 1279) (ec53995_1717_1_1104 p ec53995_1717_1_200 (ec53995_1717_1_96 p) ec53995_1717_1_628 ec53995_1717_1_661 (ec53995_1717_1_1100 p ec53995_1717_1_277 ec53995_1717_1_200 (ec53995_1717_1_976 p) (ec53995_1717_1_1221 p)) (ec53995_1717_1_1096 p ec53995_1717_1_347 (ec53995_1717_1_96 p) (ec53995_1717_1_1006 p) (ec53995_1717_1_1203 p)) (ec53995_1717_1_1190 p))) (ec53995_1717_1_1107 p ec53995_1717_1_901 ec53995_1717_1_895 Bool.false Bool.false (ec53995_1717_1_1105 p ec53995_1717_1_891 Bool.false (nat_lit 1279) (ec53995_1717_1_1104 p (ec53995_1717_1_96 p) (ec53995_1717_1_99 p) ec53995_1717_1_659 ec53995_1717_1_637 (ec53995_1717_1_1100 p ec53995_1717_1_347 (ec53995_1717_1_96 p) (ec53995_1717_1_1006 p) (ec53995_1717_1_1203 p)) (ec53995_1717_1_1220 p) (ec53995_1717_1_1193 p))) (ec53995_1717_1_1105 p ec53995_1717_1_880 Bool.false (nat_lit 127) (ec53995_1717_1_1104 p (ec53995_1717_1_434 p) (ec53995_1717_1_440 p) ec53995_1717_1_590 ec53995_1717_1_673 (ec53995_1717_1_1100 p ec53995_1717_1_245 (ec53995_1717_1_434 p) ec53995_1717_1_868 (ec53995_1717_1_1224 p)) (ec53995_1717_1_1096 p ec53995_1717_1_368 (ec53995_1717_1_440 p) (ec53995_1717_1_1030 p) (ec53995_1717_1_1187 p)) (ec53995_1717_1_43 (nat_lit 0) (ec53995_1717_1_404 p) (ec53995_1717_1_405 p) (ec53995_1717_1_1194 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec53995_1717_1_279 (ec53995_1717_1_1036 p) (Nat.add ec53995_1717_1_937 ec53995_1717_1_971) (ec53995_1717_1_404 p) (ec53995_1717_1_405 p) (ec53995_1717_1_309 ec53995_1717_1_89) (ec53995_1717_1_308 ec53995_1717_1_234) (ec53995_1717_1_1041 p ec53995_1717_1_89 (ec53995_1717_1_404 p) (ec53995_1717_1_959 p) (ec53995_1717_1_1198 p)) (ec53995_1717_1_1039 p ec53995_1717_1_234 (ec53995_1717_1_405 p) (ec53995_1717_1_1008 p) (ec53995_1717_1_1040 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec53995_1717_1_1045 p ec53995_1717_1_937 ec53995_1717_1_971 Bool.false Bool.true (ec53995_1717_1_1045 p ec53995_1717_1_683 ec53995_1717_1_744 Bool.false Bool.false (ec53995_1717_1_1044 p (ec53995_1717_1_453 p) (ec53995_1717_1_499 p) ec53995_1717_1_424 ec53995_1717_1_373 (ec53995_1717_1_1039 p ec53995_1717_1_194 (ec53995_1717_1_453 p) (ec53995_1717_1_989 p) (ec53995_1717_1_1183 p)) (ec53995_1717_1_1041 p ec53995_1717_1_61 (ec53995_1717_1_499 p) (ec53995_1717_1_812 p) (ec53995_1717_1_1204 p)) (ec53995_1717_1_479 p)) (ec53995_1717_1_1044 p (ec53995_1717_1_420 p) (ec53995_1717_1_453 p) ec53995_1717_1_445 ec53995_1717_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53995_1717_1_1043 p) (ec53995_1717_1_405 p) ec53995_1717_1_445 (ec53995_1717_1_1041 p ec53995_1717_1_234 (ec53995_1717_1_405 p) (ec53995_1717_1_1008 p) (ec53995_1717_1_1040 p))) (ec53995_1717_1_1041 p ec53995_1717_1_194 (ec53995_1717_1_453 p) (ec53995_1717_1_989 p) (ec53995_1717_1_1183 p)) (ec53995_1717_1_431 p))) (ec53995_1717_1_1045 p ec53995_1717_1_567 ec53995_1717_1_863 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_1717_1_1043 p) (ec53995_1717_1_500 p) (ec53995_1717_1_473 p) ec53995_1717_1_323 ec53995_1717_1_357 (ec53995_1717_1_1039 p (nat_lit 1) (ec53995_1717_1_500 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53995_1717_1_1214 p)) (ec53995_1717_1_1039 p ec53995_1717_1_14 (ec53995_1717_1_456 p) (ec53995_1717_1_578 p) (ec53995_1717_1_1209 p)) (ec53995_1717_1_465 p)) (ec53995_1717_1_1045 p ec53995_1717_1_633 ec53995_1717_1_607 Bool.false Bool.true (ec53995_1717_1_1044 p (ec53995_1717_1_404 p) (ec53995_1717_1_456 p) ec53995_1717_1_390 ec53995_1717_1_359 (ec53995_1717_1_1039 p ec53995_1717_1_89 (ec53995_1717_1_404 p) (ec53995_1717_1_959 p) (ec53995_1717_1_1198 p)) (ec53995_1717_1_1041 p ec53995_1717_1_14 (ec53995_1717_1_456 p) (ec53995_1717_1_578 p) (ec53995_1717_1_1209 p)) (ec53995_1717_1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1043 p) (ec53995_1717_1_499 p) (ec53995_1717_1_500 p) ec53995_1717_1_380 ec53995_1717_1_321 (ec53995_1717_1_1039 p ec53995_1717_1_61 (ec53995_1717_1_499 p) (ec53995_1717_1_812 p) (ec53995_1717_1_1204 p)) (ec53995_1717_1_1041 p (nat_lit 1) (ec53995_1717_1_500 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53995_1717_1_1214 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec53995_1717_1_478 p) (ec53995_1717_1_468 p) (ec53995_1717_1_480 p) h))))))))))))) ((by decide +kernel))

private theorem ec53995_1717_1_1472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1130 p) (Nat.add ec53995_1717_1_1162 ec53995_1717_1_1167) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1463 p (ec53995_1717_1_1464 p)

private theorem ec53995_1717_1_1473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1126 p) (Nat.add ec53995_1717_1_1163 ec53995_1717_1_1166) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1462 p (ec53995_1717_1_1465 p)

private theorem ec53995_1717_1_1474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_1717_1_729 p) (ec53995_1717_1_491 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1327 p (ec53995_1717_1_1473 p)

private theorem ec53995_1717_1_1475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_1717_1_752 p) (ec53995_1717_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1352 p (ec53995_1717_1_1472 p)

private theorem ec53995_1717_1_1476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_404 p) (ec53995_1717_1_505 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_404 p) (ec53995_1717_1_505 p)) (ec53995_1717_1_434 p) (ec53995_1717_1_752 p) (ec53995_1717_1_15 Bool.true (nat_lit 0) (nat_lit 8) (ec53995_1717_1_404 p) (ec53995_1717_1_453 p) (ec53995_1717_1_1194 p)) (ec53995_1717_1_1475 p)

private theorem ec53995_1717_1_1477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_1717_1_505 p) (ec53995_1717_1_404 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1717_1_404 p) (ec53995_1717_1_505 p) (ec53995_1717_1_1476 p)

private theorem ec53995_1717_1_1478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_572 ec53995_1717_1_525) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1081 p (ec53995_1717_1_505 p) (ec53995_1717_1_404 p) ec53995_1717_1_572 ec53995_1717_1_525 (ec53995_1717_1_1082 p (ec53995_1717_1_470 p) ec53995_1717_1_558 (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53995_1717_1_1075 p) (ec53995_1717_1_453 p) ec53995_1717_1_558 (ec53995_1717_1_1077 p ec53995_1717_1_307 (ec53995_1717_1_453 p) (ec53995_1717_1_1024 p) (ec53995_1717_1_1186 p)))) (ec53995_1717_1_1077 p ec53995_1717_1_254 (ec53995_1717_1_404 p) (ec53995_1717_1_998 p) (ec53995_1717_1_1202 p)) (ec53995_1717_1_1477 p)

private theorem ec53995_1717_1_1479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_821) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1084 p ec53995_1717_1_821 Bool.true (nat_lit 99) (ec53995_1717_1_1478 p)

private theorem ec53995_1717_1_1480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_734 ec53995_1717_1_613) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1367 p n (ec53995_1717_1_1477 p)

private theorem ec53995_1717_1_1481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 99)) ec53995_1717_1_915) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_915 Bool.true (nat_lit 99) (ec53995_1717_1_1480 p n)

private theorem ec53995_1717_1_1482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_470 p) (ec53995_1717_1_436 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1435 p (ec53995_1717_1_1474 p)

private theorem ec53995_1717_1_1483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_1717_1_436 p) (ec53995_1717_1_470 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1717_1_470 p) (ec53995_1717_1_436 p) (ec53995_1717_1_1482 p)

private theorem ec53995_1717_1_1484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_464 ec53995_1717_1_550) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1081 p (ec53995_1717_1_436 p) (ec53995_1717_1_470 p) ec53995_1717_1_464 ec53995_1717_1_550 (ec53995_1717_1_1082 p (ec53995_1717_1_406 p) ec53995_1717_1_421 (nat_lit 256) (ec53995_1717_1_1076 p ec53995_1717_1_62 (ec53995_1717_1_406 p) (ec53995_1717_1_686 p) (ec53995_1717_1_1223 p))) (ec53995_1717_1_1201 p) (ec53995_1717_1_1483 p)

private theorem ec53995_1717_1_1485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.mul (Nat.succ (nat_lit 25499)) ec53995_1717_1_790) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1084 p ec53995_1717_1_790 Bool.true (nat_lit 25499) (ec53995_1717_1_1484 p)

private theorem ec53995_1717_1_1486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) ec53995_1717_1_839 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_801 ec53995_1717_1_839) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1083 p ec53995_1717_1_801 ec53995_1717_1_839 Bool.true Bool.true (ec53995_1717_1_1485 p)

private theorem ec53995_1717_1_1487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_694 ec53995_1717_1_715) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1333 p n (ec53995_1717_1_1483 p)

private theorem ec53995_1717_1_1488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.mul (Nat.succ (nat_lit 25499)) ec53995_1717_1_934) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1182 p n ec53995_1717_1_934 Bool.true (nat_lit 25499) (ec53995_1717_1_1487 p n)

private theorem ec53995_1717_1_1489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) ec53995_1717_1_927 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_943 ec53995_1717_1_927) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1181 p n ec53995_1717_1_943 ec53995_1717_1_927 Bool.true Bool.true (ec53995_1717_1_1488 p n)

private theorem ec53995_1717_1_1490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_801 ec53995_1717_1_839) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1486 p (ec53995_1717_1_1479 p)

private theorem ec53995_1717_1_1491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1172 p n) (Nat.add ec53995_1717_1_943 ec53995_1717_1_927) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1489 p n (ec53995_1717_1_1481 p n)

private theorem ec53995_1717_1_1492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_724 ec53995_1717_1_985) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1452 p (ec53995_1717_1_1490 p)

private theorem ec53995_1717_1_1493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1075 p) (Nat.add ec53995_1717_1_972 ec53995_1717_1_1017) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1717_1_1339 p (ec53995_1717_1_1492 p)

private theorem ec53995_1717_1_1494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_114 (ec53995_1717_1_990 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1200 p n

private theorem ec53995_1717_1_1497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_28 (ec53995_1717_1_688 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1229 p n

private theorem ec53995_1717_1_1499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_87 (ec53995_1717_1_996 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1215 p n

private theorem ec53995_1717_1_1500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_152 (ec53995_1717_1_1009 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1188 p n

private theorem ec53995_1717_1_1501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1122 p n

private theorem ec53995_1717_1_1502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1119 p n

private theorem ec53995_1717_1_1503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1090 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1090 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1097 p n

private theorem ec53995_1717_1_1505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1098 p n

private theorem ec53995_1717_1_1506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1117 p n

private theorem ec53995_1717_1_1507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) (ec53995_1717_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_273 ec53995_1717_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1206 p n

private theorem ec53995_1717_1_1508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_198 (ec53995_1717_1_1018 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1205 p n

private theorem ec53995_1717_1_1509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_273 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1116 p n

private theorem ec53995_1717_1_1511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_220 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1093 p n

private theorem ec53995_1717_1_1512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_49 (ec53995_1717_1_958 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1211 p n

private theorem ec53995_1717_1_1519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1091 p n

private theorem ec53995_1717_1_1520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1124 p n

private theorem ec53995_1717_1_1522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_48 (ec53995_1717_1_912 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1222 p n

private theorem ec53995_1717_1_1524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_32 (ec53995_1717_1_690 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1216 p n

private theorem ec53995_1717_1_1525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_917 p n

private theorem ec53995_1717_1_1526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1123 p n

private theorem ec53995_1717_1_1527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_220 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1092 p n

private theorem ec53995_1717_1_1528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_273 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1118 p n

private theorem ec53995_1717_1_1529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1120 p n

private theorem ec53995_1717_1_1530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481674002555074328002564000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481674002555074328002564000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481674002555074328002564000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_498 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1173 p n

private theorem ec53995_1717_1_1531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), Not (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p)) → @LT.lt Real Real.instLT (ec53995_1717_1_478 p) (ec53995_1717_1_1495 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (h : Not (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53995_1717_1_1495 p n) (ec53995_1717_1_478 p) h

private theorem ec53995_1717_1_1532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_629 p) (ec53995_1717_1_748 p n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1525 p n

private theorem ec53995_1717_1_1533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1526 p n

private theorem ec53995_1717_1_1534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1502 p n

private theorem ec53995_1717_1_1535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_49 (ec53995_1717_1_958 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1512 p n

private theorem ec53995_1717_1_1536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) (ec53995_1717_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_273 ec53995_1717_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1507 p n

private theorem ec53995_1717_1_1538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481674002555074328002564000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481674002555074328002564000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481674002555074328002564000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481674002555074328002564000) ec53995_1717_1_498 (ec53995_1717_1_1168 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_498 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1530 p n

private theorem ec53995_1717_1_1539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1529 p n

private theorem ec53995_1717_1_1541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_87 (ec53995_1717_1_996 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1499 p n

private theorem ec53995_1717_1_1542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_28 (ec53995_1717_1_688 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1497 p n

private theorem ec53995_1717_1_1543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_273 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1528 p n

private theorem ec53995_1717_1_1544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_273 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1509 p n

private theorem ec53995_1717_1_1545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1717_1_220 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1511 p n

private theorem ec53995_1717_1_1546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1506 p n

private theorem ec53995_1717_1_1547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_198 (ec53995_1717_1_1018 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1508 p n

private theorem ec53995_1717_1_1548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1115 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1520 p n

private theorem ec53995_1717_1_1549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1505 p n

private theorem ec53995_1717_1_1550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1519 p n

private theorem ec53995_1717_1_1551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_32 (ec53995_1717_1_690 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1524 p n

private theorem ec53995_1717_1_1552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) ec53995_1717_1_48 (ec53995_1717_1_912 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1522 p n

private theorem ec53995_1717_1_1554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1717_1_220 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1527 p n

private theorem ec53995_1717_1_1557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_152 (ec53995_1717_1_1009 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1500 p n

private theorem ec53995_1717_1_1558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1090 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1090 p n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1717_1_1090 p n) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1503 p n

private theorem ec53995_1717_1_1560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) ec53995_1717_1_114 (ec53995_1717_1_990 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1494 p n

private theorem ec53995_1717_1_1565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1717_1_1115 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec53995_1717_1_1501 p n

private theorem ec53995_1717_1_1569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), Not (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p)) → @LT.lt Real Real.instLT (ec53995_1717_1_478 p) (ec53995_1717_1_1495 p n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (h : Not (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p))) ↦ ec53995_1717_1_1531 p n h

private theorem ec53995_1717_1_1570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))) → Not (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (hn : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (h : Not (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53995_1717_1_468 p) (ec53995_1717_1_478 p) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_468 p) (ec53995_1717_1_478 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 481681381252703811823208400) ec53995_1717_1_358 (ec53995_1717_1_1065 p) (Nat.add ec53995_1717_1_1051 ec53995_1717_1_1101) (ec53995_1717_1_1083 p ec53995_1717_1_1051 ec53995_1717_1_1101 Bool.true Bool.true (ec53995_1717_1_1083 p ec53995_1717_1_975 ec53995_1717_1_981 Bool.true Bool.true (ec53995_1717_1_1083 p ec53995_1717_1_920 ec53995_1717_1_442 Bool.false Bool.true (ec53995_1717_1_1084 p ec53995_1717_1_909 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_1075 p) (ec53995_1717_1_499 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_500 p) ec53995_1717_1_428) ec53995_1717_1_488 ec53995_1717_1_784 (ec53995_1717_1_1076 p ec53995_1717_1_179 (ec53995_1717_1_499 p) (ec53995_1717_1_969 p) (ec53995_1717_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_1075 p) (ec53995_1717_1_500 p) ec53995_1717_1_428 ec53995_1717_1_400 ec53995_1717_1_605 (ec53995_1717_1_1077 p ec53995_1717_1_9 (ec53995_1717_1_500 p) ec53995_1717_1_250 (ec53995_1717_1_1228 p)) (ec53995_1717_1_1086 p ec53995_1717_1_401 ec53995_1717_1_571 (nat_lit 1) (ec53995_1717_1_1077 p ec53995_1717_1_314 ec53995_1717_1_401 (ec53995_1717_1_1046 p) (ec53995_1717_1_1078 p)))) (ec53995_1717_1_565 p (ec53995_1717_1_468 p) (ec53995_1717_1_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 48) ec53995_1717_1_273 (ec53995_1717_1_1113 p n) (Nat.add ec53995_1717_1_980 ec53995_1717_1_984) (ec53995_1717_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_1717_1_468 p)) ec53995_1717_1_423 (Nat.mul (nat_lit 2) ec53995_1717_1_391) (ec53995_1717_1_1536 p n) (ec53995_1717_1_1565 p n (ec53995_1717_1_468 p) ec53995_1717_1_391 (nat_lit 2) (ec53995_1717_1_1543 p n ec53995_1717_1_87 (ec53995_1717_1_468 p) (ec53995_1717_1_1564 p n) (ec53995_1717_1_1547 p n))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec53995_1717_1_1548 p n ec53995_1717_1_980 ec53995_1717_1_984 Bool.true Bool.true (ec53995_1717_1_1548 p n ec53995_1717_1_759 ec53995_1717_1_830 Bool.true Bool.false (ec53995_1717_1_1534 p n ec53995_1717_1_733 Bool.true (nat_lit 1) (ec53995_1717_1_1533 p n (ec53995_1717_1_478 p) (ec53995_1717_1_1559 p n) ec53995_1717_1_413 ec53995_1717_1_452 (ec53995_1717_1_1543 p n ec53995_1717_1_198 (ec53995_1717_1_478 p) (ec53995_1717_1_1018 p n) (ec53995_1717_1_1197 p n)) (ec53995_1717_1_1544 p n ec53995_1717_1_221 (ec53995_1717_1_1559 p n) (ec53995_1717_1_1563 p n) (ec53995_1717_1_1546 p n)) (ec53995_1717_1_1569 p n h))) (ec53995_1717_1_1534 p n ec53995_1717_1_803 Bool.false (nat_lit 1) (ec53995_1717_1_1539 p n (ec53995_1717_1_1559 p n) (ec53995_1717_1_1562 p n) ec53995_1717_1_451 ec53995_1717_1_592 (ec53995_1717_1_1543 p n ec53995_1717_1_221 (ec53995_1717_1_1559 p n) (ec53995_1717_1_1563 p n) (ec53995_1717_1_1546 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_1115 p n) (ec53995_1717_1_640 p) (ec53995_1717_1_1537 p n) ec53995_1717_1_316 ec53995_1717_1_377 (ec53995_1717_1_1544 p n (nat_lit 1) (ec53995_1717_1_640 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec53995_1717_1_1542 p n)) (ec53995_1717_1_1544 p n ec53995_1717_1_48 (ec53995_1717_1_1537 p n) (ec53995_1717_1_1555 p n) (ec53995_1717_1_1541 p n))) (ec53995_1717_1_1532 p n)))) (ec53995_1717_1_1548 p n ec53995_1717_1_651 ec53995_1717_1_902 Bool.false Bool.true (ec53995_1717_1_1534 p n ec53995_1717_1_620 Bool.false (nat_lit 1) (ec53995_1717_1_1539 p n (ec53995_1717_1_640 p) (ec53995_1717_1_468 p) ec53995_1717_1_326 ec53995_1717_1_393 (ec53995_1717_1_1543 p n (nat_lit 1) (ec53995_1717_1_640 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec53995_1717_1_1542 p n)) (ec53995_1717_1_1544 p n ec53995_1717_1_87 (ec53995_1717_1_468 p) (ec53995_1717_1_1564 p n) (ec53995_1717_1_1547 p n)) (ec53995_1717_1_967 p))) (ec53995_1717_1_1548 p n ec53995_1717_1_647 ec53995_1717_1_680 Bool.false Bool.true (ec53995_1717_1_1534 p n ec53995_1717_1_627 Bool.false (nat_lit 1) (ec53995_1717_1_1539 p n (ec53995_1717_1_1537 p n) (ec53995_1717_1_1540 p n) ec53995_1717_1_378 ec53995_1717_1_346 (ec53995_1717_1_1543 p n ec53995_1717_1_48 (ec53995_1717_1_1537 p n) (ec53995_1717_1_1555 p n) (ec53995_1717_1_1541 p n)) (ec53995_1717_1_1544 p n ec53995_1717_1_28 (ec53995_1717_1_1540 p n) (ec53995_1717_1_688 p) (ec53995_1717_1_1552 p n)) (ec53995_1717_1_1199 p n))) (ec53995_1717_1_1533 p n (ec53995_1717_1_1553 p n) (ec53995_1717_1_478 p) ec53995_1717_1_375 ec53995_1717_1_423 (ec53995_1717_1_1565 p n (ec53995_1717_1_1540 p n) ec53995_1717_1_353 (nat_lit 2) (ec53995_1717_1_1543 p n ec53995_1717_1_28 (ec53995_1717_1_1540 p n) (ec53995_1717_1_688 p) (ec53995_1717_1_1552 p n))) (ec53995_1717_1_1536 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_1717_1_478 p) (ec53995_1717_1_1553 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_1717_1_478 p) (ec53995_1717_1_1553 p n)) (ec53995_1717_1_499 p) (ec53995_1717_1_822 p n) (ec53995_1717_1_565 p (ec53995_1717_1_1540 p n) (ec53995_1717_1_480 p)) (ec53995_1717_1_1419 p n (ec53995_1717_1_1470 p n (ec53995_1717_1_1468 p n (ec53995_1717_1_1181 p n ec53995_1717_1_1063 ec53995_1717_1_1027 Bool.false Bool.true (ec53995_1717_1_1328 p n hn (ec53995_1717_1_1182 p n ec53995_1717_1_1000 Bool.false (nat_lit 99) (ec53995_1717_1_1180 p n (ec53995_1717_1_1561 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_1717_1_70 n) (ec53995_1717_1_654 p)) ec53995_1717_1_745 ec53995_1717_1_965 (ec53995_1717_1_1174 p n ec53995_1717_1_395 (ec53995_1717_1_1561 p n) (ec53995_1717_1_1151 p n) (ec53995_1717_1_1225 p n)) (ec53995_1717_1_1179 p n (ec53995_1717_1_70 n) (ec53995_1717_1_654 p) ec53995_1717_1_755 ec53995_1717_1_764 (ec53995_1717_1_1538 p n ec53995_1717_1_422 (ec53995_1717_1_70 n) (ec53995_1717_1_1159 p n) (ec53995_1717_1_1210 p n)) (ec53995_1717_1_1538 p n ec53995_1717_1_447 (ec53995_1717_1_654 p) (ec53995_1717_1_1164 p n) (ec53995_1717_1_1170 p n))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_1717_1_39 n) (ec53995_1717_1_629 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec53995_1717_1_220 (ec53995_1717_1_1071 p n) (Nat.add ec53995_1717_1_936 ec53995_1717_1_845) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_1717_1_1537 p n) (nat_lit 0) (ec53995_1717_1_261 ec53995_1717_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_1717_1_1568 p n)) (ec53995_1717_1_1545 p n ec53995_1717_1_32 (ec53995_1717_1_1537 p n) (ec53995_1717_1_690 p) (ec53995_1717_1_1535 p n)) (nat_lit 0) ((by decide +kernel)) (ec53995_1717_1_1549 p n ec53995_1717_1_936 ec53995_1717_1_845 Bool.true Bool.false (ec53995_1717_1_1549 p n ec53995_1717_1_667 ec53995_1717_1_754 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_1717_1_1568 p n) (ec53995_1717_1_478 p) (ec53995_1717_1_1559 p n) ec53995_1717_1_372 ec53995_1717_1_389 (ec53995_1717_1_1545 p n ec53995_1717_1_114 (ec53995_1717_1_478 p) (ec53995_1717_1_1556 p n) (ec53995_1717_1_1557 p n)) (ec53995_1717_1_1554 p n ec53995_1717_1_152 (ec53995_1717_1_1559 p n) (ec53995_1717_1_1567 p n) (ec53995_1717_1_1550 p n)) (ec53995_1717_1_1569 p n h)) (ec53995_1717_1_1558 p n (ec53995_1717_1_1559 p n) (ec53995_1717_1_1562 p n) ec53995_1717_1_402 ec53995_1717_1_513 (ec53995_1717_1_1545 p n ec53995_1717_1_152 (ec53995_1717_1_1559 p n) (ec53995_1717_1_1567 p n) (ec53995_1717_1_1550 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_1717_1_1568 p n) (ec53995_1717_1_640 p) (ec53995_1717_1_1537 p n) ec53995_1717_1_285 ec53995_1717_1_319 (ec53995_1717_1_1554 p n (nat_lit 1) (ec53995_1717_1_640 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53995_1717_1_1551 p n)) (ec53995_1717_1_1554 p n ec53995_1717_1_32 (ec53995_1717_1_1537 p n) (ec53995_1717_1_690 p) (ec53995_1717_1_1535 p n))) (ec53995_1717_1_1532 p n))) (ec53995_1717_1_1549 p n ec53995_1717_1_544 ec53995_1717_1_610 Bool.false Bool.false (ec53995_1717_1_1558 p n (ec53995_1717_1_640 p) (ec53995_1717_1_468 p) ec53995_1717_1_281 ec53995_1717_1_354 (ec53995_1717_1_1545 p n (nat_lit 1) (ec53995_1717_1_640 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53995_1717_1_1551 p n)) (ec53995_1717_1_1554 p n ec53995_1717_1_49 (ec53995_1717_1_468 p) (ec53995_1717_1_1566 p n) (ec53995_1717_1_1560 p n)) (ec53995_1717_1_967 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1717_1_1568 p n) (ec53995_1717_1_468 p) (ec53995_1717_1_478 p) ec53995_1717_1_344 ec53995_1717_1_370 (ec53995_1717_1_1545 p n ec53995_1717_1_49 (ec53995_1717_1_468 p) (ec53995_1717_1_1566 p n) (ec53995_1717_1_1560 p n)) (ec53995_1717_1_1554 p n ec53995_1717_1_114 (ec53995_1717_1_478 p) (ec53995_1717_1_1556 p n) (ec53995_1717_1_1557 p n)) h_1)))))))) (ec53995_1717_1_1491 p n))))))))))))))) (ec53995_1717_1_1084 p ec53995_1717_1_396 Bool.true (nat_lit 120420345313175952949247929) (ec53995_1717_1_1081 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1717_1_79 (nat_lit 0) ec53995_1717_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_1717_1_1075 p)) (ec53995_1717_1_1236 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53995_1717_1_1269 p)) (ec53995_1717_1_1493 p)) ((by decide +kernel))) (ec53995_1717_1_1471 p)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- One anchor split and one split for each letter occurrence (number of leaves). -/
theorem birth {n : ℕ} (hn : n ≤ exp ((p.B : ℝ) ^ 30)) :
    1 / Q p + n * (1 / Q p) ≤ p.tol := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53995_1717_1_942 p n) (ec53995_1717_1_478 p)) (ec53995_1717_1_1570 p n hn))

variable (η : ℝ) {C : Type}

variable {η}

theorem charge_nonneg (hη : 0 ≤ η) (f : Expr C (Letter p.B)) : 0 ≤ charge p η f := by
  have hm : 0 ≤ log f.mass := log_nonneg (by exact_mod_cast f.mass_pos)
  have := overhead_nonneg p
  unfold charge splitCharge
  positivity

theorem exp_charge (f : Expr C (Letter p.B)) :
    exp (charge p η f) = f.mass * exp (splitCharge p η f) := by
  rw [charge, exp_add, exp_log (Nat.cast_pos.mpr f.mass_pos)]

variable (η)

theorem charge_diag (z : ℤ) (keep : C → Bool) (i : C) :
    |((if keep i then z else 0 : ℤ) : ℝ)| ≤ exp (charge p η (.diag z keep)) := by
  rw [exp_charge]
  split <;> simp [Expr.mass, splitCharge, Expr.deg]

theorem charge_block (i j : C) (l : Letter p.B) :
    charge p η (.block i j l) = ((p.B : ℝ) ^ 3 + l.cost * η) + overhead p := by
  simp [charge, splitCharge, Expr.mass, Expr.deg]
  ring

theorem charge_mul (f g : Expr C (Letter p.B)) :
    charge p η (.mul f g) = charge p η f + charge p η g := by
  have hm (e : Expr C (Letter p.B)) : (e.mass : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr e.mass_pos.ne'
  simp only [charge, splitCharge, Expr.mass, Expr.deg, Nat.cast_mul, Nat.cast_add]
  rw [log_mul (hm _) (hm _)]
  ring

variable {η}

/-- With input log-width `h`, absolute widths of both branches add up to
no more than the charged absolute width for their sum. -/
theorem charge_add (hη : 0 ≤ η) (h : ℝ) (f g : Expr C (Letter p.B)) :
    exp (h + charge p η f) + exp (h + charge p η g) ≤
      exp (h + charge p η (.add f g)) := by
  have := overhead_nonneg p
  rw [exp_add, exp_add, exp_add, ← mul_add, exp_charge, exp_charge, exp_charge,
    Expr.mass, Nat.cast_add, add_mul]
  simp only [splitCharge, Expr.deg]
  gcongr <;> simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

variable {ι : Type*} {s : Finset ι} {f : ι → R}

lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs

lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]

end Ring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

variable {E' X Y Z : Type}

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Pure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Push
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

end

section
variable [CommSemiring K]

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

end


/-! ## Expansion -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction calculus on views

In particular the key principle: presenting a tensor via a comap
view is equivalent to pushing the coefficients forward via fiber
sums. Consequently instead of working on the canonical expansion,
one may use *any* expansion on a layout inducing the same local
relations, with the same push-forward recipe.

We work first at the level of restrictions with local kernels over a
specified subring. This is useful throughout, including to exhibit
algebraic degenerations over a field extension. Reindexings,
duplications etc. work over any subring, thus also give price
inequalities for any of our prices.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y Z K : Type} [CommRing K]

/-- Apply a kernel that may depend on the input summand, provided
it uses only the corresponding local information. -/
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm

/-- Present a tensor on one layout or another. If the first layout
can locally decode the second, the second expansion is a local image. -/
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y Z K : Type} [CommRing K]

section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}

/-- Any realization restricts to the canonical one. -/
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

/-- Group terms according to an arbitrary function. -/
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing views

Restriction, reindexing, products, expansion, and basic values.

The restrictions here use kernels pure over a subring.
For a mixed classical/tensor system one may append outputs of a
pure kernel into layout-indexed labels; see `Price.cost_append`,
`Price.cost_kernel`. One may group arbitrarily many assignments
via a local function and add their coefficients; see
`Price.cost_push`. The case of perfect local coding in both
directions becomes simply `Price.cost_comap`. These operations
combine to avoid explicit manipulations with layouts and local
linear maps.

For converting to/from the bare `Price` API:
* Represent a layout-based tensor as a view: `Price.cost_view`.
* Represent a view on any layout via padding: `Price.cost_realize`.
* Collapse or change sites and pad at once: `Price.cost_map`.
* The latter also gives a fixed tensor to vary with site placement.

All apply directly to thermal or cold prices; many also work
for prices on abstract sites.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Price

open View

variable (p : Price W v)

/-! ## Basic reindexing -/

section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

end

/-! ## Realizations and placement -/

/-! ## Kernels -/

/-! ## Basic values -/

/-! ## Products -/

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl

theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy])
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]) (by rw [hu])
  exact this.2 rfl

theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩

theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩

theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))

end Square

variable {f : Hom S T}

/-- To prove the birth bound it suffices to exhibit a suitable
presentation of each contextual extension (amalgamation) and prove
the bound there. -/
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p

theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩

variable {g : Hom S U} {h : Hom T V} {i : Hom U V}

theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip

theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Can
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building sequences of births

Convenient proof rules for `Can`. With these rules one can reflect
the linear order of construction in a Lean proof.

A typical step is of the form

    refine h.bind δ ?_ ?_

where `h : Can S ε P`. We must check the budget for the whole
construction is at least ε + δ. Then

    intro T f x hx

gives a signal `x : T.E → A` and a guarantee

    hx : ∀ U g, P U (f.trans g) (x ∘ g)

(which may be tested at the identity); the remaining goal concerns
building in `T` with budget δ. Subsequent manipulations of the signal
in this or later states are by pure functions using `x` pulled back
along the appropriate projections.

Independent constructions can be put together with `Can.pi`.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}

theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩

theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩

/-- Convenient binding with budget bookkeeping delayed by subtraction. -/
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k

/-- Finish by a pure computation on the signal. This may depend
on the original labels too. -/
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)

theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k

/-- A construction can be postponed and used at a later state. -/
theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)

theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Realization
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing a clock job

See the ERH manuscript, “Integral realization and estimates”. We construct only the
Correction output, as an integral signal `r`. See `Clock.realization`. The construction is
given in terms of the `Expr` syntax and independent of the specific formula synthesis method.

Initially we split the anchor into its cells, producing an integral vector. We run the
formula on that vector, using one split for each letter occurrence: each `block` operation
reads one whole vector component, multiplies by the letter, splits, and extracts one
component of the resulting vector. This agrees with the manuscript's prescription for
applying a letter after single-cell selection. Finally we sum over end cells.

Apart from controlling widths with a charge invariant, we must budget birth errors. We
use `Birth.Can`, so that composition adds errors; all postconditions persist at later
stages. The total error allowance for the formula depends just on the number of leaves.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth NumberField Real

namespace Realization

variable {C R : Type} [Fintype C] [CommRing R]

variable [DecidableEq C] {p : Params} {η : ℝ} {hold : (S : State) → C → (S.E → R) → Prop}

/-- Run an expression. The log-width invariant: we are granted enough allowance for
the input and the entire charge; this sum bounds the log-width of the output. -/
theorem canRun (hsplit : CanSplit p hold) (hη : 0 ≤ η)
    (e : Expr C (Letter p.B))
    {h : ℝ} (hh : 0 ≤ h) (hbudget : h + charge p η e ≤ Q p)
    (S : State) (letters : Letter p.B → S.E → R) (x : S.E → C → R)
    (hl : ∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η))
    (hx : ∀ i c, WidthLE (x i c) h) :
    Can S (e.leaves * (1 / Q p)) fun T f (y : T.E → C → R) =>
      (∀ i c, WidthLE (y i c) (h + charge p η e)) ∧
      Run (hold T) (fun l => letters l ∘ f) e (Function.swap (x ∘ f)) (Function.swap y) := by
  induction e generalizing h S with
  | diag z keep =>
    refine Can.pure (fun i c => (if keep c then z else 0) • x i c) (by simp [Expr.leaves]) ?_
    intro T f
    refine ⟨fun i c => ?_, .diag ..⟩
    rw [Function.comp_apply, zsmul_eq_mul, add_comm]
    exact (WidthLE.intCast (charge_diag p η z keep c)).mul (hx _ _)
  | block dst src l =>
    -- Spend the letter cost, then score_approx the overhead to split.
    rw [charge_block, ← add_assoc] at hbudget ⊢
    have hp := hsplit S (letters l * fun i => x i src) (by positivity)
      (le_trans (le_add_of_nonneg_right (overhead_nonneg p)) hbudget)
      (fun i => by rw [add_comm]; exact (hl _ _).mul (hx _ _))
    rw [Expr.leaves, Nat.cast_one, one_mul]
    refine hp.map (fun _ v => Pi.single dst (v dst)) ?_
    rintro T f v ⟨hv, hs⟩
    refine ⟨fun i c => ?_, ?_⟩
    · simp only [Pi.single_apply]
      split
      · exact hv _ _
      · exact .zero
    · have heq :
          Function.swap (fun i => (Pi.single dst (v i dst) : C → R)) =
            Pi.single dst (Function.swap v dst) := by
        ext c i
        by_cases hc : c = dst <;> simp [hc, Function.swap]
      rw [heq]
      exact .block hs
  | add a b ia ib =>
    -- Evaluate the two branches, each fitting by charge_add.
    have hab := charge_add p hη h a b
    have ha := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans hab)
    have hb := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans hab)
    rw [Expr.leaves, Nat.cast_add, add_mul]
    have hp := (ia hh (ha.trans hbudget) S letters x hl hx).prod
      (ib hh (hb.trans hbudget) S letters x hl hx)
    refine hp.map (fun _ z => z.1 + z.2) ?_
    rintro T f z ⟨⟨hu, hurun⟩, ⟨hv, hvrun⟩⟩
    exact ⟨fun i c => (hu i c).add_of_le (hv i c) hab, hurun.add hvrun⟩
  | mul a b ia ib =>
    -- Run b, then run a on its already-computed vector output.
    rw [charge_mul, add_comm (charge p η a), ← add_assoc] at hbudget ⊢
    have hb := (le_add_of_nonneg_right (charge_nonneg p hη a)).trans hbudget
    rw [Expr.leaves, Nat.cast_add, add_mul, add_comm (_ * (1 / Q p))]
    refine (ib hh hb S letters x hl hx).bind _ le_rfl ?_
    intro T f y hy
    refine (ia (add_nonneg hh (charge_nonneg p hη b)) hbudget T (fun l => letters l ∘ f) y
      (fun _ _ => hl _ _) (hy T (.id T)).1).weaken ?_
    rintro U g z ⟨hz, hzrun⟩
    exact ⟨hz, hzrun.mul (hy U g).2⟩

end Realization

open Realization
open Fan (Bin)

/-- Realize a correction formula on the integral letters.

* A wall cell is picked for each bin of the fan, tall off its open sector.
* At birth error at most `p.tol`, we can obtain an integral `r` and a full trace,
  with split outputs held in the corresponding walls.
* Here `η` accounts for the log-width of `γ` in a low letter `γ b + A`.
  At most `d - m` such charges accumulate, fewer than the full scaled degree `d`. -/
theorem realization_q846_oai (hsplit : Fan.SplittingThm) (K : Type) [Field K] [NumberField K] :
    ∃ B₀ : ℕ, ∀ p : Params, B₀ ≤ p.B →
      ∀ {n} (fan : Fan n)
      (_ : (Fintype.card (Bin n) : ℝ) ≤ exp ((p.B : ℝ) ^ 4))
      {t : Bin n → ℝ} {e} (_ : IsCorrection p t e)
      (ends : Finset (Bin n)) {η : ℝ} (_ : 0 ≤ η) (_ : η ≤ (p.B : ℝ) ^ 402)
      (S : State) (letters : Letter p.B → S.E → 𝓞 K) (y : S.E → 𝓞 K),
      (∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η)) →
      (∀ i, WidthLE (y i) p.B) →
      ∃ wall : Bin n → Cell, (∀ c P, P ∉ fan.inside c → p.Z * ‖P‖ ≤ (wall c).support P) ∧
      Can S p.tol fun T f (r : T.E → 𝓞 K) =>
        (∀ i, WidthLE (r i) (((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200)) ∧
        Trace (fun c => T.center.HoldsOn (wall c)) (fun l => letters l ∘ f) (y ∘ f) e ends r := by
  obtain ⟨C, hC⟩ := hsplit K
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge C
  refine ⟨B₀, ?_⟩
  intro p hp n fan hcard t e he ends η hη hη' S letters y hl hy
  -- Fix walls and specialize the fan lemma to split from the origin.
  have hCQ := (hB₀.trans (Nat.cast_le.mpr hp)).trans (base_le_Q p)
  have hn : n ≤ Fintype.card (Bin n) := by simp
  obtain ⟨wall, hwall, hw⟩ := (hC _ hCQ).split fan
    ((Nat.cast_le.mpr hn).trans (hcard.trans (cells_le_Q p)))
  refine ⟨wall, fun c P h => ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (walls_le_Q p) (norm_nonneg _)) (hwall c P h)
  have canSplit : CanSplit (R := 𝓞 K) p (fun T c => T.center.HoldsOn (wall c)) := by
    intro T z h hlo hhi hz
    have hcan := hw T ⊥ z hlo hhi hz (by
      rintro _ rfl
      exact T.view.holds_zero _)
    simp only [bot_sup_eq] at hcan
    refine hcan.weaken ?_
    rintro U g v ⟨hs, hv, hvw⟩
    exact ⟨hvw, ⟨by funext i; rw [Finset.sum_apply]; exact hs i, hv⟩⟩
  -- Split anchor, run, sum end cells.
  refine (canSplit S y (Nat.cast_nonneg _) (base_le_Q p) hy).bind _ (birth p he.leaves) ?_
  intro T f x hx
  have hwidth := width_with_charge_q846 p hη he
  have hbudget := le_trans (le_add_of_nonneg_right (by positivity))
    (hwidth.trans (width_le_Q_q846 p hη hη'))
  have hrun := canRun canSplit hη e
    (add_nonneg (Nat.cast_nonneg _) (overhead_nonneg p)) hbudget T (fun l => letters l ∘ f) x
    (fun _ _ => hl _ _) (hx T (.id T)).1
  refine hrun.map (fun _ z => ∑ c ∈ ends, z c) ?_
  rintro U g z ⟨hz, hzrun⟩
  refine ⟨fun i => ?_, _, _, (hx U g).2, hzrun, by funext i; rw [Finset.sum_apply]⟩
  have hends : ends.card ≤ exp ((p.B : ℝ) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_univ ends)).trans hcard
  exact (WidthLE.sum_of_card (fun c _ => hz i c) hends).mono hwidth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.realization_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.realization_q846_oai
