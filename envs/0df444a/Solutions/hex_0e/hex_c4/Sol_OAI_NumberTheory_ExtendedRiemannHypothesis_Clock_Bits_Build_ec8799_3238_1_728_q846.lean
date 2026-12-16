-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_728_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:36:01.309202+00:00
-- url     : https://prove2.me/submissions/b82bf77f-755b-4a1b-b009-33ecd12527ba

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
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
import Mathlib.Topology.Order.WithTop
import Definitions.hex_cb.hex_f7.Def_OAIQ846ER031
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Result
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

private theorem ec8799_2327_1_7 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec8799_2327_1_10 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_2327_1_7 p).2

private theorem ec8799_2327_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec8799_2327_1_27) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec8799_2327_1_27 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_2327_1_27

private theorem ec8799_2327_1_49 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_2327_1_22)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec8799_2327_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_2327_1_22

private theorem ec8799_2327_1_50 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec8799_2327_1_66 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec8799_2327_1_27) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec8799_2327_1_27 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec8799_2327_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_23 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_23 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_2327_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_2327_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_23 p) → @LE.le Real Real.instLE (ec8799_2327_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_23 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_23 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)).2.2.2.2

private theorem ec8799_2327_1_77 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_21 p) ec8799_2327_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_21 p) ec8799_2327_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_2327_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_21 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_21 p) → @LE.le Real Real.instLE (ec8799_2327_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_21 p) ec8799_2327_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_2327_1_21 p) ec8799_2327_1_22 ((by decide +kernel))).2

private theorem ec8799_2327_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_75 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_75 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_75 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_75 p) → @LE.le Real Real.instLE (ec8799_2327_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_2327_1_75 p)

private theorem ec8799_2327_1_97 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_75 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) ec8799_2327_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) ec8799_2327_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_2327_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_75 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_75 p) → @LE.le Real Real.instLE (ec8799_2327_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) ec8799_2327_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_2327_1_78 p ec8799_2327_1_25 ((by decide +kernel))).2

private theorem ec8799_2327_1_98 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) ec8799_2327_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_2327_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_75 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_2327_1_75 p) → @LE.le Real Real.instLE (ec8799_2327_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_2327_1_75 p) ec8799_2327_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_2327_1_78 p ec8799_2327_1_18 ((by decide +kernel))).2.2

private theorem ec8799_2327_1_103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec8799_2327_1_86 (ec8799_2327_1_24 p)) (ec8799_2327_1_24 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec8799_2327_1_86 (ec8799_2327_1_24 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec8799_2327_1_104 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95 ec8799_2327_1_28 ec8799_2327_1_95 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95

private theorem ec8799_2327_1_105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95

private theorem ec8799_2327_1_110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95

private theorem ec8799_2327_1_142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) ec8799_2327_1_26 (ec8799_2327_1_129 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)

private theorem ec8799_2327_1_143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_26 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)

private theorem ec8799_2327_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_26 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)

private theorem ec8799_2327_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_145 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_2327_1_145 p)

private theorem ec8799_2327_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_2327_1_145 p)

private theorem ec8799_2327_1_154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec8799_2327_1_84 (ec8799_2327_1_109 p)) (ec8799_2327_1_109 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec8799_2327_1_84 (ec8799_2327_1_109 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec8799_2327_1_165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_145 p) ec8799_2327_1_60 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_145 p) (Nat.mul (Nat.succ n) ec8799_2327_1_60) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_2327_1_145 p) ec8799_2327_1_60

private theorem ec8799_2327_1_189 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95 ec8799_2327_1_3 ec8799_2327_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95 ec8799_2327_1_3 ec8799_2327_1_51 ec8799_2327_1_68 ec8799_2327_1_104

private theorem ec8799_2327_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_145 p) ec8799_2327_1_72 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_145 p) ec8799_2327_1_82 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_145 p) (Nat.add ec8799_2327_1_72 ec8799_2327_1_82) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_2327_1_145 p) ec8799_2327_1_72 ec8799_2327_1_82

private theorem ec8799_2327_1_198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_20 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p)

private theorem ec8799_2327_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p) ec8799_2327_1_20 (ec8799_2327_1_195 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p)

private theorem ec8799_2327_1_200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_20 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p)

private theorem ec8799_2327_1_232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) ec8799_2327_1_4 (ec8799_2327_1_64 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) ec8799_2327_1_4 (ec8799_2327_1_108 p) (ec8799_2327_1_64 p) (ec8799_2327_1_142 p)

private theorem ec8799_2327_1_233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_26 ec8799_2327_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_143 p ec8799_2327_1_4 (ec8799_2327_1_108 p) (ec8799_2327_1_64 p) (ec8799_2327_1_142 p)

private theorem ec8799_2327_1_242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)) (ec8799_2327_1_24 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_26 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_144 p (nat_lit 1) (ec8799_2327_1_24 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec8799_2327_1_232 p)

private theorem ec8799_2327_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p) ec8799_2327_1_0 (ec8799_2327_1_119 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p) ec8799_2327_1_0 (ec8799_2327_1_155 p) (ec8799_2327_1_119 p) (ec8799_2327_1_199 p)

private theorem ec8799_2327_1_272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_145 p) (Nat.add ec8799_2327_1_53 ec8799_2327_1_59) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_2327_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec8799_2327_1_24 p)) (ec8799_2327_1_108 p) ec8799_2327_1_53 ec8799_2327_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_2327_1_145 p) (ec8799_2327_1_24 p) ec8799_2327_1_45 (nat_lit 1000) (ec8799_2327_1_143 p (nat_lit 1) (ec8799_2327_1_24 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec8799_2327_1_232 p))) (ec8799_2327_1_144 p ec8799_2327_1_4 (ec8799_2327_1_108 p) (ec8799_2327_1_64 p) (ec8799_2327_1_142 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec8799_2327_1_108 p) (ec8799_2327_1_24 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec8799_2327_1_103 p))

private theorem ec8799_2327_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_122 (ec8799_2327_1_276 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) ec8799_2327_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_14)) (Nat.mul n ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_14 ec8799_2327_1_130

private theorem ec8799_2327_1_293 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_2327_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95 (Nat.add ec8799_2327_1_71 ec8799_2327_1_85) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_2327_1_51 (nat_lit 0) (ec8799_2327_1_33 ec8799_2327_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_2327_1_107) (ec8799_2327_1_105 ec8799_2327_1_3 ec8799_2327_1_51 ec8799_2327_1_68 ec8799_2327_1_104) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_2327_1_107 ec8799_2327_1_71 ec8799_2327_1_85 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_2327_1_107 ec8799_2327_1_57 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_2327_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_2327_1_38 (nat_lit 0) ec8799_2327_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_2327_1_107) (ec8799_2327_1_110 (nat_lit 1) ec8799_2327_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_2327_1_189) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_2327_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_2327_1_38) ec8799_2327_1_51 ec8799_2327_1_54 ec8799_2327_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_2327_1_107 ec8799_2327_1_38 ec8799_2327_1_41 (nat_lit 1000000) (ec8799_2327_1_105 (nat_lit 1) ec8799_2327_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_2327_1_189)) (ec8799_2327_1_110 ec8799_2327_1_3 ec8799_2327_1_51 ec8799_2327_1_68 ec8799_2327_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_2327_1_51 ec8799_2327_1_38 Bool.false (nat_lit 1000000) (nat_lit 0) ec8799_2327_1_30)))

private theorem ec8799_2327_1_294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) ec8799_2327_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_12)) (Nat.mul n ec8799_2327_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_12 ec8799_2327_1_184

private theorem ec8799_2327_1_295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_24 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_2327_1_51 (ec8799_2327_1_24 p) ec8799_2327_1_293 (ec8799_2327_1_66 p)

private theorem ec8799_2327_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_121 (ec8799_2327_1_275 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p)

private theorem ec8799_2327_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_120 (ec8799_2327_1_274 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_118 (ec8799_2327_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_118 ec8799_2327_1_17 (ec8799_2327_1_273 p) (ec8799_2327_1_300 p)

private theorem ec8799_2327_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_115 (ec8799_2327_1_269 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p)

private theorem ec8799_2327_1_305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_111 (ec8799_2327_1_266 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_111 (ec8799_2327_1_160 p) (ec8799_2327_1_266 p) (ec8799_2327_1_304 p)

private theorem ec8799_2327_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_102 (ec8799_2327_1_263 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_102 (ec8799_2327_1_114 p) (ec8799_2327_1_263 p) (ec8799_2327_1_305 p)

private theorem ec8799_2327_1_307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_13 p) ec8799_2327_1_163 → @LE.le Real Real.instLE (ec8799_2327_1_114 p) (ec8799_2327_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_175 ec8799_2327_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (ec8799_2327_1_114 p) (ec8799_2327_1_13 p) ec8799_2327_1_175 ec8799_2327_1_163 (ec8799_2327_1_280 p ec8799_2327_1_102 (ec8799_2327_1_114 p) (ec8799_2327_1_263 p) (ec8799_2327_1_305 p))

private theorem ec8799_2327_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p) (ec8799_2327_1_306 p)

private theorem ec8799_2327_1_309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p) (ec8799_2327_1_306 p)

private theorem ec8799_2327_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_101 (ec8799_2327_1_262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p) (ec8799_2327_1_306 p)

private theorem ec8799_2327_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_42 p) ec8799_2327_1_158 → @LE.le Real Real.instLE (ec8799_2327_1_94 p) (ec8799_2327_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_173 ec8799_2327_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (ec8799_2327_1_94 p) (ec8799_2327_1_42 p) ec8799_2327_1_173 ec8799_2327_1_158 (ec8799_2327_1_309 p)

private theorem ec8799_2327_1_312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p) (ec8799_2327_1_310 p)

private theorem ec8799_2327_1_313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_39 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p) (ec8799_2327_1_310 p)

private theorem ec8799_2327_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_99 (ec8799_2327_1_260 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p) (ec8799_2327_1_310 p)

private theorem ec8799_2327_1_315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_46 p) ec8799_2327_1_156 → @LE.le Real Real.instLE (ec8799_2327_1_39 p) (ec8799_2327_1_46 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_170 ec8799_2327_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (ec8799_2327_1_39 p) (ec8799_2327_1_46 p) ec8799_2327_1_170 ec8799_2327_1_156 (ec8799_2327_1_313 p)

private theorem ec8799_2327_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_17) ec8799_2327_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_39 p) ec8799_2327_1_17)) (Nat.add ec8799_2327_1_170 ec8799_2327_1_181) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_290 p (ec8799_2327_1_39 p) ec8799_2327_1_17 ec8799_2327_1_170 ec8799_2327_1_181 (ec8799_2327_1_313 p)

private theorem ec8799_2327_1_317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p) (ec8799_2327_1_314 p)

private theorem ec8799_2327_1_318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p) (ec8799_2327_1_314 p)

private theorem ec8799_2327_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_93 (ec8799_2327_1_255 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p) (ec8799_2327_1_314 p)

private theorem ec8799_2327_1_320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_39 p) ec8799_2327_1_171 → @LE.le Real Real.instLE ec8799_2327_1_65 (ec8799_2327_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_169 ec8799_2327_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p ec8799_2327_1_65 (ec8799_2327_1_39 p) ec8799_2327_1_169 ec8799_2327_1_171 (ec8799_2327_1_317 p)

private theorem ec8799_2327_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_89) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p) (ec8799_2327_1_319 p)

private theorem ec8799_2327_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_89 (ec8799_2327_1_253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p) (ec8799_2327_1_319 p)

private theorem ec8799_2327_1_323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_89) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p) (ec8799_2327_1_319 p)

private theorem ec8799_2327_1_324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec8799_2327_1_79 p)) ec8799_2327_1_150 → @Eq Real (ec8799_2327_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec8799_2327_1_79 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_167 ec8799_2327_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_283 p (ec8799_2327_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec8799_2327_1_79 p)) ec8799_2327_1_167 ec8799_2327_1_150 (ec8799_2327_1_321 p)

private theorem ec8799_2327_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_12 ec8799_2327_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_117 p) ec8799_2327_1_12) (Nat.add ec8799_2327_1_166 ec8799_2327_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_2327_1_279 p) (ec8799_2327_1_117 p) ec8799_2327_1_12 ec8799_2327_1_166 ec8799_2327_1_183 (ec8799_2327_1_323 p)

private theorem ec8799_2327_1_326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_13 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_87) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p) (ec8799_2327_1_322 p)

private theorem ec8799_2327_1_327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_13 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_87) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p) (ec8799_2327_1_322 p)

private theorem ec8799_2327_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_87 (ec8799_2327_1_247 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p) (ec8799_2327_1_322 p)

private theorem ec8799_2327_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) ec8799_2327_1_15 ec8799_2327_1_234 ec8799_2327_1_180 (ec8799_2327_1_290 p ec8799_2327_1_31 ec8799_2327_1_11 ec8799_2327_1_188 ec8799_2327_1_187 (ec8799_2327_1_294 p (nat_lit 6) (ec8799_2327_1_301 p)) (ec8799_2327_1_280 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))) (ec8799_2327_1_278 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p))

private theorem ec8799_2327_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_329 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec8799_2327_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_80) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p) (ec8799_2327_1_328 p)

private theorem ec8799_2327_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_80 (ec8799_2327_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p) (ec8799_2327_1_328 p)

private theorem ec8799_2327_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_80) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p) (ec8799_2327_1_328 p)

private theorem ec8799_2327_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 641279)) ec8799_2327_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_248 Bool.false (nat_lit 641279) (ec8799_2327_1_330 p)

private theorem ec8799_2327_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_13 p)) ec8799_2327_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_42 p) (ec8799_2327_1_13 p))) (Nat.add ec8799_2327_1_159 ec8799_2327_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_290 p (ec8799_2327_1_42 p) (ec8799_2327_1_13 p) ec8799_2327_1_159 ec8799_2327_1_164 (ec8799_2327_1_331 p)

private theorem ec8799_2327_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_76 (ec8799_2327_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p) (ec8799_2327_1_332 p)

private theorem ec8799_2327_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_46 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p) (ec8799_2327_1_332 p)

private theorem ec8799_2327_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_46 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p) (ec8799_2327_1_332 p)

private theorem ec8799_2327_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_2327_1_46 p))) (Nat.mul (nat_lit 500) ec8799_2327_1_157) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p (ec8799_2327_1_46 p) ec8799_2327_1_157 (nat_lit 500) (ec8799_2327_1_337 p)

private theorem ec8799_2327_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_74 (ec8799_2327_1_225 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p) (ec8799_2327_1_336 p)

private theorem ec8799_2327_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_96 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p) (ec8799_2327_1_336 p)

private theorem ec8799_2327_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p) (ec8799_2327_1_336 p)

private theorem ec8799_2327_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_39 p) ec8799_2327_1_17)) (Nat.add ec8799_2327_1_170 ec8799_2327_1_181) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_316 p (ec8799_2327_1_280 p ec8799_2327_1_118 ec8799_2327_1_17 (ec8799_2327_1_273 p) (ec8799_2327_1_300 p))

private theorem ec8799_2327_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_252 ec8799_2327_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_252 ec8799_2327_1_241 Bool.false Bool.false (ec8799_2327_1_334 p)

private theorem ec8799_2327_1_345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_117 p) ec8799_2327_1_12) (Nat.add ec8799_2327_1_166 ec8799_2327_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_325 p (ec8799_2327_1_302 p)

private theorem ec8799_2327_1_346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_96 p) ec8799_2327_1_153 → @Eq Real (ec8799_2327_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_2327_1_46 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_161 ec8799_2327_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_2327_1_46 p)) (ec8799_2327_1_96 p) ec8799_2327_1_161 ec8799_2327_1_153 (ec8799_2327_1_339 p)

private theorem ec8799_2327_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p) (ec8799_2327_1_340 p)

private theorem ec8799_2327_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p) (ec8799_2327_1_340 p)

private theorem ec8799_2327_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_67 (ec8799_2327_1_201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p) (ec8799_2327_1_340 p)

private theorem ec8799_2327_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_94 p) ec8799_2327_1_174 → @Eq Real (ec8799_2327_1_94 p) (ec8799_2327_1_96 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_151 ec8799_2327_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (ec8799_2327_1_96 p) (ec8799_2327_1_94 p) ec8799_2327_1_151 ec8799_2327_1_174 (ec8799_2327_1_341 p)

private theorem ec8799_2327_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_114 p) ec8799_2327_1_176 → @Eq Real (ec8799_2327_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_39 p) ec8799_2327_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_231 ec8799_2327_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_39 p) ec8799_2327_1_17) (ec8799_2327_1_114 p) ec8799_2327_1_231 ec8799_2327_1_176 (ec8799_2327_1_343 p)

private theorem ec8799_2327_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec8799_2327_1_79 p)) (Nat.mul (nat_lit 40) ec8799_2327_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_289 p (ec8799_2327_1_79 p) ec8799_2327_1_147 (nat_lit 40) (ec8799_2327_1_348 p)

private theorem ec8799_2327_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec8799_2327_1_79 p))) (Nat.mul (nat_lit 60) ec8799_2327_1_146) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p (ec8799_2327_1_79 p) ec8799_2327_1_146 (nat_lit 60) (ec8799_2327_1_347 p)

private theorem ec8799_2327_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (ec8799_2327_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162 (ec8799_2327_1_349 p)

private theorem ec8799_2327_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_63 ec8799_2327_1_162 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162 (ec8799_2327_1_349 p)

private theorem ec8799_2327_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_2327_1_116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162 (ec8799_2327_1_349 p)

private theorem ec8799_2327_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_65 ec8799_2327_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_179 ec8799_2327_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p ec8799_2327_1_15 ec8799_2327_1_65 ec8799_2327_1_179 ec8799_2327_1_168 (ec8799_2327_1_280 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p)) (ec8799_2327_1_318 p)

private theorem ec8799_2327_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_179 ec8799_2327_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_357 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec8799_2327_1_51 Bool.false (nat_lit 1000000) (nat_lit 1) ec8799_2327_1_30)

private theorem ec8799_2327_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_40 ec8799_2327_1_112 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_116 p) ec8799_2327_1_139 → @Eq Real (ec8799_2327_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec8799_2327_1_79 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_152 ec8799_2327_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec8799_2327_1_79 p)) (ec8799_2327_1_116 p) ec8799_2327_1_152 ec8799_2327_1_139 (ec8799_2327_1_353 p)

private theorem ec8799_2327_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_160 p) ec8799_2327_1_178 → @LT.lt Real Real.instLT (ec8799_2327_1_116 p) (ec8799_2327_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_140 ec8799_2327_1_178) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_284 p (ec8799_2327_1_116 p) (ec8799_2327_1_160 p) ec8799_2327_1_140 ec8799_2327_1_178 (ec8799_2327_1_356 p)

private theorem ec8799_2327_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_19 ec8799_2327_1_88 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 641279)) ec8799_2327_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_228 Bool.false (nat_lit 641279) (ec8799_2327_1_358 p)

private theorem ec8799_2327_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90)) (Nat.mul (nat_lit 594) ec8799_2327_1_135) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_90 ec8799_2327_1_135 (nat_lit 594) (ec8799_2327_1_361 p)

private theorem ec8799_2327_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_12 ec8799_2327_1_183 → @Eq Real ec8799_2327_1_12 ec8799_2327_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_135 ec8799_2327_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p ec8799_2327_1_90 ec8799_2327_1_12 ec8799_2327_1_135 ec8799_2327_1_183 (ec8799_2327_1_361 p)

private theorem ec8799_2327_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_9 ec8799_2327_1_38 ec8799_2327_1_58 (ec8799_2327_1_365 p)

private theorem ec8799_2327_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_9 ec8799_2327_1_58 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_9 ec8799_2327_1_38 ec8799_2327_1_58 (ec8799_2327_1_365 p)

private theorem ec8799_2327_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_9 ec8799_2327_1_38 ec8799_2327_1_58 (ec8799_2327_1_365 p)

private theorem ec8799_2327_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14)) (Nat.mul (nat_lit 6) ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_292 p (nat_lit 6) (ec8799_2327_1_366 p)

private theorem ec8799_2327_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec8799_2327_1_14)) (Nat.mul (nat_lit 3) ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_292 p (nat_lit 3) (ec8799_2327_1_366 p)

private theorem ec8799_2327_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) (Nat.mul (nat_lit 256) ec8799_2327_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_289 p ec8799_2327_1_14 ec8799_2327_1_131 (nat_lit 256) (ec8799_2327_1_364 p)

private theorem ec8799_2327_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_137 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_141 ec8799_2327_1_137 (ec8799_2327_1_368 p)

private theorem ec8799_2327_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_264 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_230 ec8799_2327_1_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_230 ec8799_2327_1_264 Bool.false Bool.false (ec8799_2327_1_367 p)

private theorem ec8799_2327_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p (nat_lit 1) ec8799_2327_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145990096)) (ec8799_2327_1_371 p)

private theorem ec8799_2327_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p (nat_lit 1) ec8799_2327_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145990096)) (ec8799_2327_1_371 p)

private theorem ec8799_2327_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_90 ec8799_2327_1_136 → @Eq Real ec8799_2327_1_90 ec8799_2327_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_128 ec8799_2327_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p ec8799_2327_1_38 ec8799_2327_1_90 ec8799_2327_1_128 ec8799_2327_1_136 (ec8799_2327_1_372 p)

private theorem ec8799_2327_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_16 ec8799_2327_1_125 → @Eq Real ec8799_2327_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_133 ec8799_2327_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec8799_2327_1_14) ec8799_2327_1_16 ec8799_2327_1_133 ec8799_2327_1_125 (ec8799_2327_1_374 p)

private theorem ec8799_2327_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_11 ec8799_2327_1_185 → @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) ec8799_2327_1_11 ec8799_2327_1_134 ec8799_2327_1_185 (ec8799_2327_1_373 p)

private theorem ec8799_2327_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_2327_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add (nat_lit 0) ec8799_2327_1_127) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_284 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_2327_1_38 (nat_lit 0) ec8799_2327_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_2327_1_279 p)) (ec8799_2327_1_370 p)

private theorem ec8799_2327_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add (nat_lit 0) ec8799_2327_1_127) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_383 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec8799_2327_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 12788185)) ec8799_2327_1_132) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_132 Bool.true (nat_lit 12788185) (ec8799_2327_1_384 p)

private theorem ec8799_2327_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec8799_2327_1_114 p) (ec8799_2327_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_175 ec8799_2327_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_307 p (ec8799_2327_1_327 p)

private theorem ec8799_2327_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_12 ec8799_2327_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_135 ec8799_2327_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_369 p (ec8799_2327_1_302 p)

private theorem ec8799_2327_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_135 ec8799_2327_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_387 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec8799_2327_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec8799_2327_1_65 (ec8799_2327_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_169 ec8799_2327_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_320 p (ec8799_2327_1_312 p)

private theorem ec8799_2327_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_382 p (ec8799_2327_1_278 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))

private theorem ec8799_2327_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec8799_2327_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 3851455)) ec8799_2327_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_218 Bool.false (nat_lit 3851455) (ec8799_2327_1_388 p)

private theorem ec8799_2327_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_169 ec8799_2327_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_389 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec8799_2327_1_51 (ec8799_2327_1_24 p) (ec8799_2327_1_66 p) ec8799_2327_1_293)

private theorem ec8799_2327_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 641279)) ec8799_2327_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_219 Bool.false (nat_lit 641279) (ec8799_2327_1_391 p)

private theorem ec8799_2327_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 641279)) ec8799_2327_1_223) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_223 Bool.false (nat_lit 641279) (ec8799_2327_1_393 p)

private theorem ec8799_2327_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_221 ec8799_2327_1_224) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_221 ec8799_2327_1_224 Bool.false Bool.false (ec8799_2327_1_392 p)

private theorem ec8799_2327_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec8799_2327_1_94 p) (ec8799_2327_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_173 ec8799_2327_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_311 p (ec8799_2327_1_333 p)

private theorem ec8799_2327_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_175 ec8799_2327_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_386 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_2327_1_108 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec8799_2327_1_10 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) ec8799_2327_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_108 p) (nat_lit 0) ec8799_2327_1_52 (ec8799_2327_1_148 p) (ec8799_2327_1_233 p) (nat_lit 0) ((by decide +kernel)) (ec8799_2327_1_190 p Bool.true Bool.false (ec8799_2327_1_165 p Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_2327_1_145 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_24 p) (nat_lit 0) ec8799_2327_1_47 (ec8799_2327_1_149 p) (ec8799_2327_1_242 p) (ec8799_2327_1_295 p))) (ec8799_2327_1_272 p))))

private theorem ec8799_2327_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_117 p) ec8799_2327_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_177 ec8799_2327_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_283 p (ec8799_2327_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_117 p) ec8799_2327_1_12) ec8799_2327_1_177 ec8799_2327_1_229 (ec8799_2327_1_280 p ec8799_2327_1_111 (ec8799_2327_1_160 p) (ec8799_2327_1_266 p) (ec8799_2327_1_304 p)) (ec8799_2327_1_345 p)

private theorem ec8799_2327_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_39 p) ec8799_2327_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_231 ec8799_2327_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_351 p (ec8799_2327_1_278 p ec8799_2327_1_102 (ec8799_2327_1_114 p) (ec8799_2327_1_263 p) (ec8799_2327_1_305 p))

private theorem ec8799_2327_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_222 Bool.false (nat_lit 1279) (ec8799_2327_1_398 p)

private theorem ec8799_2327_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_173 ec8799_2327_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_2327_1_92 p) (ec8799_2327_1_23 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_2327_1_81 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec8799_2327_1_7 p).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_91 p) (ec8799_2327_1_92 p) ((ec8799_2327_1_77 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_24 p) (ec8799_2327_1_21 p) (ec8799_2327_1_295 p) (ec8799_2327_1_50 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec8799_2327_1_92 p) (ec8799_2327_1_91 p) (ec8799_2327_1_49 p))))

private theorem ec8799_2327_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_29 ec8799_2327_1_16)) (Nat.add ec8799_2327_1_186 ec8799_2327_1_126) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_290 p ec8799_2327_1_29 ec8799_2327_1_16 ec8799_2327_1_186 ec8799_2327_1_126 (ec8799_2327_1_294 p (nat_lit 3) (ec8799_2327_1_301 p)) (ec8799_2327_1_378 p)

private theorem ec8799_2327_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec8799_2327_1_116 p) (ec8799_2327_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_140 ec8799_2327_1_178) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_363 p (ec8799_2327_1_278 p ec8799_2327_1_111 (ec8799_2327_1_160 p) (ec8799_2327_1_266 p) (ec8799_2327_1_304 p))

private theorem ec8799_2327_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_231 ec8799_2327_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_400 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec8799_2327_1_108 p) (ec8799_2327_1_24 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec8799_2327_1_103 p) ((by decide +kernel))).1 (ec8799_2327_1_295 p))

private theorem ec8799_2327_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_94 p) (ec8799_2327_1_96 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_151 ec8799_2327_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_350 p (ec8799_2327_1_308 p)

private theorem ec8799_2327_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_217 Bool.false (nat_lit 1279) (ec8799_2327_1_402 p)

private theorem ec8799_2327_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_151 ec8799_2327_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_2327_1_92 p) (ec8799_2327_1_91 p) (ec8799_2327_1_49 p))

private theorem ec8799_2327_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec8799_2327_1_39 p) (ec8799_2327_1_46 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_170 ec8799_2327_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_315 p (ec8799_2327_1_338 p)

private theorem ec8799_2327_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_17 ec8799_2327_1_182 → @Eq Real ec8799_2327_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_29 ec8799_2327_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_210 ec8799_2327_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_29 ec8799_2327_1_16) ec8799_2327_1_17 ec8799_2327_1_210 ec8799_2327_1_182 (ec8799_2327_1_403 p)

private theorem ec8799_2327_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_246 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_227 ec8799_2327_1_246) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_227 ec8799_2327_1_246 Bool.false Bool.false (ec8799_2327_1_401 p)

private theorem ec8799_2327_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_244 Bool.false (nat_lit 1279) (ec8799_2327_1_405 p)

private theorem ec8799_2327_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_211 Bool.false (nat_lit 1279) (ec8799_2327_1_408 p)

private theorem ec8799_2327_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_170 ec8799_2327_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_409 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_2327_1_24 p) (ec8799_2327_1_21 p) (ec8799_2327_1_50 p) (ec8799_2327_1_295 p))

private theorem ec8799_2327_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 639999)) ec8799_2327_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_212 Bool.false (nat_lit 639999) (ec8799_2327_1_414 p)

private theorem ec8799_2327_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_216 ec8799_2327_1_204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_216 ec8799_2327_1_204 Bool.false Bool.false (ec8799_2327_1_413 p)

private theorem ec8799_2327_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_42 p) (ec8799_2327_1_13 p))) (Nat.add ec8799_2327_1_159 ec8799_2327_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_335 p (ec8799_2327_1_326 p)

private theorem ec8799_2327_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_261 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_214 ec8799_2327_1_261) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_214 ec8799_2327_1_261 Bool.false Bool.false (ec8799_2327_1_415 p)

private theorem ec8799_2327_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (ec8799_2327_1_79 p) ec8799_2327_1_147 → @Eq Real (ec8799_2327_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_42 p) (ec8799_2327_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_208 ec8799_2327_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_42 p) (ec8799_2327_1_13 p)) (ec8799_2327_1_79 p) ec8799_2327_1_208 ec8799_2327_1_147 (ec8799_2327_1_417 p)

private theorem ec8799_2327_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec8799_2327_1_79 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_167 ec8799_2327_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_324 p (ec8799_2327_1_352 p)

private theorem ec8799_2327_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_167 ec8799_2327_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_420 p (ec8799_2327_1_98 p).1

private theorem ec8799_2327_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_29 ec8799_2327_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_210 ec8799_2327_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_410 p (ec8799_2327_1_278 p ec8799_2327_1_118 ec8799_2327_1_17 (ec8799_2327_1_273 p) (ec8799_2327_1_300 p))

private theorem ec8799_2327_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_210 ec8799_2327_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_422 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec8799_2327_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 63)) ec8799_2327_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_207 Bool.false (nat_lit 63) (ec8799_2327_1_421 p)

private theorem ec8799_2327_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_240 Bool.false (nat_lit 1279) (ec8799_2327_1_423 p)

private theorem ec8799_2327_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_2327_1_46 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_161 ec8799_2327_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_346 p (ec8799_2327_1_342 p)

private theorem ec8799_2327_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_161 ec8799_2327_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_426 p (ec8799_2327_1_77 p).2.1

private theorem ec8799_2327_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_205 Bool.false (nat_lit 1279) (ec8799_2327_1_427 p)

private theorem ec8799_2327_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_206 ec8799_2327_1_209) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_206 ec8799_2327_1_209 Bool.false Bool.false (ec8799_2327_1_428 p)

private theorem ec8799_2327_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec8799_2327_1_79 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_152 ec8799_2327_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_362 p (ec8799_2327_1_354 p)

private theorem ec8799_2327_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_152 ec8799_2327_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_430 p (ec8799_2327_1_97 p).2.1

private theorem ec8799_2327_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 63)) ec8799_2327_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_203 Bool.false (nat_lit 63) (ec8799_2327_1_431 p)

private theorem ec8799_2327_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_90 ec8799_2327_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_128 ec8799_2327_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_380 p (ec8799_2327_1_359 p)

private theorem ec8799_2327_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_128 ec8799_2327_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_433 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_2327_1_90 ec8799_2327_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec8799_2327_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_376 p (ec8799_2327_1_375 p)

private theorem ec8799_2327_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_435 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_2327_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 12788185)) ec8799_2327_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_192 Bool.false (nat_lit 12788185) (ec8799_2327_1_434 p)

private theorem ec8799_2327_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 15044)) ec8799_2327_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_196 Bool.false (nat_lit 15044) (ec8799_2327_1_436 p)

private theorem ec8799_2327_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_249 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_194 ec8799_2327_1_249) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_194 ec8799_2327_1_249 Bool.false Bool.false (ec8799_2327_1_437 p)

private theorem ec8799_2327_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_133 ec8799_2327_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_381 p (ec8799_2327_1_379 p)

private theorem ec8799_2327_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_133 ec8799_2327_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_440 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec8799_2327_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_197 ec8799_2327_1_226) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_197 ec8799_2327_1_226 Bool.false Bool.false (ec8799_2327_1_438 p)

private theorem ec8799_2327_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.mul (Nat.succ (nat_lit 1279)) ec8799_2327_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_286 p ec8799_2327_1_191 Bool.false (nat_lit 1279) (ec8799_2327_1_441 p)

private theorem ec8799_2327_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_193 ec8799_2327_1_251) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_193 ec8799_2327_1_251 Bool.false Bool.false (ec8799_2327_1_443 p)

private theorem ec8799_2327_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_2327_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2327_1_42 p) (ec8799_2327_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_208 ec8799_2327_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_419 p (ec8799_2327_1_348 p)

private theorem ec8799_2327_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_221 ec8799_2327_1_224) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_396 p (ec8799_2327_1_394 p)

private theorem ec8799_2327_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_252 ec8799_2327_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_344 p (ec8799_2327_1_425 p)

private theorem ec8799_2327_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_254 ec8799_2327_1_259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_254 ec8799_2327_1_259 Bool.false Bool.false (ec8799_2327_1_446 p)

private theorem ec8799_2327_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_227 ec8799_2327_1_246) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_411 p (ec8799_2327_1_412 p)

private theorem ec8799_2327_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_216 ec8799_2327_1_204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_416 p (ec8799_2327_1_432 p)

private theorem ec8799_2327_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_197 ec8799_2327_1_226) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_442 p (ec8799_2327_1_395 p)

private theorem ec8799_2327_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_206 ec8799_2327_1_209) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_429 p (ec8799_2327_1_424 p)

private theorem ec8799_2327_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_250 ec8799_2327_1_270) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_250 ec8799_2327_1_270 Bool.false Bool.false (ec8799_2327_1_452 p)

private theorem ec8799_2327_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_230 ec8799_2327_1_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_377 p (ec8799_2327_1_447 p)

private theorem ec8799_2327_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_214 ec8799_2327_1_261) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_418 p (ec8799_2327_1_449 p)

private theorem ec8799_2327_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_265 ec8799_2327_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_265 ec8799_2327_1_268 Bool.false Bool.false (ec8799_2327_1_455 p)

private theorem ec8799_2327_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_194 ec8799_2327_1_249) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_439 p (ec8799_2327_1_450 p)

private theorem ec8799_2327_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_193 ec8799_2327_1_251) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_444 p (ec8799_2327_1_451 p)

private theorem ec8799_2327_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_250 ec8799_2327_1_270) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_453 p (ec8799_2327_1_454 p)

private theorem ec8799_2327_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_254 ec8799_2327_1_259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_448 p (ec8799_2327_1_458 p)

private theorem ec8799_2327_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) ec8799_2327_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_271 ec8799_2327_1_296) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_287 p ec8799_2327_1_271 ec8799_2327_1_296 Bool.false Bool.false (ec8799_2327_1_460 p)

private theorem ec8799_2327_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p)) → @LT.lt Real Real.instLT (ec8799_2327_1_106 p) (ec8799_2327_1_155 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_2327_1_155 p) (ec8799_2327_1_106 p) h

private theorem ec8799_2327_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_109 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p) (Nat.add ec8799_2327_1_70 ec8799_2327_1_83) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_109 p) (nat_lit 0) (ec8799_2327_1_36 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_2327_1_202 p)) (ec8799_2327_1_198 p (nat_lit 1) (ec8799_2327_1_109 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_2327_1_256 p)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_2327_1_202 p) ec8799_2327_1_70 ec8799_2327_1_83 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_2327_1_202 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_155 p) (nat_lit 0) ec8799_2327_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_2327_1_202 p)) (ec8799_2327_1_200 p ec8799_2327_1_0 (ec8799_2327_1_155 p) (ec8799_2327_1_119 p) (ec8799_2327_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_106 p) (ec8799_2327_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec8799_2327_1_75 p) ec8799_2327_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1 (ec8799_2327_1_462 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_2327_1_202 p) (ec8799_2327_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_2327_1_109 p)) ec8799_2327_1_55 ec8799_2327_1_61 (ec8799_2327_1_198 p ec8799_2327_1_0 (ec8799_2327_1_155 p) (ec8799_2327_1_119 p) (ec8799_2327_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_2327_1_202 p) (ec8799_2327_1_109 p) ec8799_2327_1_43 (nat_lit 2) (ec8799_2327_1_200 p (nat_lit 1) (ec8799_2327_1_109 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_2327_1_256 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec8799_2327_1_155 p) (ec8799_2327_1_109 p) Bool.false (nat_lit 2) (nat_lit 0) (ec8799_2327_1_154 p))))

private theorem ec8799_2327_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_75 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_2327_1_75 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_2327_1_75 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_2327_1_109 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec8799_2327_1_98 p).2 ((ec8799_2327_1_69 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_108 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p) ec8799_2327_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_108 p) (nat_lit 0) ec8799_2327_1_52 (ec8799_2327_1_148 p) (ec8799_2327_1_233 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec8799_2327_1_190 p Bool.false Bool.false (ec8799_2327_1_165 p Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_2327_1_145 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_2327_1_24 p) (nat_lit 0) ec8799_2327_1_47 (ec8799_2327_1_149 p) (ec8799_2327_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec8799_2327_1_272 p))) (ec8799_2327_1_10 p)))) (ec8799_2327_1_463 p h))

private theorem ec8799_2327_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec8799_2327_1_155 p) (ec8799_2327_1_106 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (Nat.add ec8799_2327_1_297 ec8799_2327_1_298) (ec8799_2327_1_287 p ec8799_2327_1_297 ec8799_2327_1_298 Bool.true Bool.false (ec8799_2327_1_287 p ec8799_2327_1_267 ec8799_2327_1_291 Bool.true Bool.false (ec8799_2327_1_287 p ec8799_2327_1_238 ec8799_2327_1_258 Bool.true Bool.false (ec8799_2327_1_287 p ec8799_2327_1_215 ec8799_2327_1_138 Bool.true Bool.true (ec8799_2327_1_286 p ec8799_2327_1_213 Bool.true (nat_lit 63) (ec8799_2327_1_404 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec8799_2327_1_106 p) (ec8799_2327_1_155 p) (ec8799_2327_1_462 p h) ((ec8799_2327_1_97 p).1 (ec8799_2327_1_464 p h))))) (ec8799_2327_1_385 p)) (ec8799_2327_1_457 p)) (ec8799_2327_1_459 p)) (ec8799_2327_1_461 p (ec8799_2327_1_456 p (ec8799_2327_1_287 p ec8799_2327_1_245 ec8799_2327_1_257 Bool.false Bool.false (ec8799_2327_1_286 p ec8799_2327_1_243 Bool.false (nat_lit 63) (ec8799_2327_1_399 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec8799_2327_1_155 p) (ec8799_2327_1_109 p) Bool.false (nat_lit 2) (nat_lit 1) (ec8799_2327_1_154 p) ((by decide +kernel))).1 (ec8799_2327_1_463 p h)))) (ec8799_2327_1_287 p ec8799_2327_1_237 ec8799_2327_1_220 Bool.false Bool.false (ec8799_2327_1_286 p ec8799_2327_1_236 Bool.false (nat_lit 1279) (ec8799_2327_1_445 p ((ec8799_2327_1_69 p).2.2.2.2.2.2.1 (ec8799_2327_1_464 p h)))) (ec8799_2327_1_407 p)))))) ((by decide +kernel))

private theorem ec8799_3238_1_1 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec8799_3238_1_13 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)).1

private theorem ec8799_3238_1_28 :
    ∀ (n : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) c) :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3238_1_16 n)

private theorem ec8799_3238_1_31 :
    ∀ (u n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) n)) (@LT.lt Real Real.instLT (ec8799_3238_1_19 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) n)) :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec8799_3238_1_19 u)

private theorem ec8799_3238_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec8799_3238_1_26) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec8799_3238_1_26 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_3238_1_26

private theorem ec8799_3238_1_36 :
    ∀ (n : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3238_1_16 n)

private theorem ec8799_3238_1_40 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec8799_3238_1_2 Bit ec_h1) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec8799_3238_1_2 Bit ec_h1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec8799_3238_1_2 Bit ec_h1) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec8799_3238_1_43 :
    ∀ (u n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_19 u)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LE.le Real Real.instLE (ec8799_3238_1_19 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_3238_1_19 u)

private theorem ec8799_3238_1_51 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec8799_3238_1_21) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec8799_3238_1_21 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec8799_3238_1_21

private theorem ec8799_3238_1_56 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_24 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (ec8799_3238_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_3238_1_24 p)

private theorem ec8799_3238_1_57 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec8799_3238_1_21), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 s ec8799_3238_1_21 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec8799_3238_1_21

private theorem ec8799_3238_1_58 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3238_1_29 p)

private theorem ec8799_3238_1_61 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec8799_3238_1_21) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec8799_3238_1_21

private theorem ec8799_3238_1_64 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec8799_3238_1_21) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec8799_3238_1_21

private theorem ec8799_3238_1_65 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec8799_3238_1_21) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec8799_3238_1_21

private theorem ec8799_3238_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec8799_3238_1_71 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_3238_1_27)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec8799_3238_1_27) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3238_1_1 p ec8799_3238_1_27

private theorem ec8799_3238_1_82 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec8799_3238_1_26) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec8799_3238_1_26 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec8799_3238_1_97 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n (ec8799_3238_1_91 Bit ec_h1 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (@Nat.cast Real Real.instNatCast (ec8799_3238_1_91 Bit ec_h1 p))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul n (ec8799_3238_1_91 Bit ec_h1 p)

private theorem ec8799_3238_1_99 :
    ∀ (u : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) ec8799_3238_1_23)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) ec8799_3238_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_3238_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_19 u)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LE.le Real Real.instLE (ec8799_3238_1_19 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) ec8799_3238_1_23) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (u : Nat) ↦ (ec8799_3238_1_43 u ec8799_3238_1_23 ((by decide +kernel))).2

private theorem ec8799_3238_1_100 :
    ∀ (u : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) ec8799_3238_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) ec8799_3238_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_3238_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_19 u)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_19 u) → @LE.le Real Real.instLE (ec8799_3238_1_19 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_19 u) ec8799_3238_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (u : Nat) ↦ (ec8799_3238_1_43 u ec8799_3238_1_22 ((by decide +kernel))).2

private theorem ec8799_3238_1_103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) ec8799_3238_1_27)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) ec8799_3238_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_3238_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_24 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (ec8799_3238_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3238_1_24 p) ec8799_3238_1_27) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_3238_1_56 p ec8799_3238_1_27 ((by decide +kernel))).2

private theorem ec8799_3238_1_104 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (ec8799_3238_1_46 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_46 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_46 Bit ec_h1) → @LE.le Real Real.instLE (ec8799_3238_1_46 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (ec8799_3238_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_46 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_24 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_46 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_24 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)).2.2.2.2.2.2

private theorem ec8799_3238_1_119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Nat), @LE.le Nat instLENat (ec8799_3238_1_110 p) b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec8799_3238_1_110 p)) (@Nat.cast Real Real.instNatCast b) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_3238_1_110 p)

private theorem ec8799_3238_1_126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec8799_3238_1_110 p)) (@Nat.cast Real Real.instNatCast u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_119 p u hu

private theorem ec8799_3238_1_137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_130 p) → @LE.le Real Real.instLE (ec8799_3238_1_130 p) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_130 p)

private theorem ec8799_3238_1_140 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_101 Bit ec_h1 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_101 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_101 Bit ec_h1 p) → @LE.le Real Real.instLE (ec8799_3238_1_101 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_101 Bit ec_h1 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_101 Bit ec_h1 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ (ec8799_3238_1_36 n (ec8799_3238_1_101 Bit ec_h1 p)).2.2.2.2.2.2

private theorem ec8799_3238_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LT.lt Real Real.instLT (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LE.le Real Real.instLE (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_123 u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_123 u)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_58 p (ec8799_3238_1_123 u)

private theorem ec8799_3238_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LT.lt Real Real.instLT (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LE.le Real Real.instLE (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_125 u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_125 u)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_58 p (ec8799_3238_1_125 u)

private theorem ec8799_3238_1_149 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec8799_3238_1_146 Bit ec_h1 p)) (ec8799_3238_1_146 Bit ec_h1 p) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_3238_1_146 Bit ec_h1 p)

private theorem ec8799_3238_1_151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_125 u) → @LE.le Real Real.instLE (ec8799_3238_1_125 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_125 u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_125 u)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ (ec8799_3238_1_147 p u).2.2.2.2

private theorem ec8799_3238_1_152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_29 p) → @LE.le Real Real.instLE (ec8799_3238_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_123 u) → @LE.le Real Real.instLE (ec8799_3238_1_123 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_123 u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_123 u)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ (ec8799_3238_1_144 p u).2.2.2.2

private theorem ec8799_3238_1_153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136 ec8799_3238_1_34 ec8799_3238_1_136 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136

private theorem ec8799_3238_1_156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136

private theorem ec8799_3238_1_158 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136

private theorem ec8799_3238_1_160 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec8799_3238_1_154 Bit ec_h1 p n) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_154 Bit ec_h1 p n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3238_1_154 Bit ec_h1 p n)

private theorem ec8799_3238_1_172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LT.lt Real Real.instLT (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_162 p u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_162 p u)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_36 n (ec8799_3238_1_162 p u)

private theorem ec8799_3238_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_162 p u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_162 p u)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ (ec8799_3238_1_172 p u n).2.2.2.2

private theorem ec8799_3238_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_163 p u) ec8799_3238_1_117) (ec8799_3238_1_163 p u) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec8799_3238_1_163 p u) ec8799_3238_1_117 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec8799_3238_1_216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) (y a b c : Real), @Eq Real (ec8799_3238_1_215 p u) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_215 p u) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3238_1_215 p u)

private theorem ec8799_3238_1_219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @Eq Real (ec8799_3238_1_215 p u) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_215 p u) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3238_1_215 p u)

private theorem ec8799_3238_1_222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec8799_3238_1_70 (ec8799_3238_1_189 p u)) (ec8799_3238_1_189 p u) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec8799_3238_1_70 (ec8799_3238_1_189 p u) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_3238_1_22)

private theorem ec8799_3238_1_232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136 ec8799_3238_1_4 ec8799_3238_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136 ec8799_3238_1_4 ec8799_3238_1_68 ec8799_3238_1_85 ec8799_3238_1_153

private theorem ec8799_3238_1_268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_64 (ec8799_3238_1_259 p u)

private theorem ec8799_3238_1_271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) ec8799_3238_1_21 (ec8799_3238_1_259 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_57 (ec8799_3238_1_259 p u)

private theorem ec8799_3238_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_61 (ec8799_3238_1_259 p u)

private theorem ec8799_3238_1_298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) ec8799_3238_1_21 (ec8799_3238_1_293 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_57 (ec8799_3238_1_293 p u)

private theorem ec8799_3238_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_64 (ec8799_3238_1_293 p u)

private theorem ec8799_3238_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_61 (ec8799_3238_1_293 p u)

private theorem ec8799_3238_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec8799_3238_1_215 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec8799_3238_1_189 p u))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec8799_3238_1_215 p u) (ec8799_3238_1_189 p u) Bool.false (nat_lit 2) (nat_lit 0) (ec8799_3238_1_222 p u)

private theorem ec8799_3238_1_338 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_64 (ec8799_3238_1_334 Bit ec_h1 p u n)

private theorem ec8799_3238_1_339 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_61 (ec8799_3238_1_334 Bit ec_h1 p u n)

private theorem ec8799_3238_1_342 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_57 (ec8799_3238_1_334 Bit ec_h1 p u n)

private theorem ec8799_3238_1_344 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (ec8799_3238_1_171 Bit ec_h1 p n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p) (ec8799_3238_1_86 n ec8799_3238_1_39) (ec8799_3238_1_146 Bit ec_h1 p) (ec8799_3238_1_171 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3238_1_101 Bit ec_h1 p)) (ec8799_3238_1_28 n ec8799_3238_1_39 (ec8799_3238_1_146 Bit ec_h1 p) (ec8799_3238_1_146 Bit ec_h1 p) (ec8799_3238_1_149 Bit ec_h1 p))

private theorem ec8799_3238_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) ec8799_3238_1_6 (ec8799_3238_1_200 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_65 (ec8799_3238_1_259 p u) ec8799_3238_1_6 (ec8799_3238_1_163 p u) (ec8799_3238_1_200 p u) (ec8799_3238_1_271 p u)

private theorem ec8799_3238_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) ec8799_3238_1_6 (ec8799_3238_1_200 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_65 (ec8799_3238_1_293 p u) ec8799_3238_1_6 (ec8799_3238_1_215 p u) (ec8799_3238_1_200 p u) (ec8799_3238_1_298 p u)

private theorem ec8799_3238_1_388 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) ec8799_3238_1_6 (ec8799_3238_1_276 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_65 (ec8799_3238_1_334 Bit ec_h1 p u n) ec8799_3238_1_6 (ec8799_3238_1_244 Bit ec_h1 p u n) (ec8799_3238_1_276 Bit ec_h1 p u n) (ec8799_3238_1_342 Bit ec_h1 p u n)

private theorem ec8799_3238_1_395 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3238_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec8799_3238_1_34 ec8799_3238_1_136 (Nat.add ec8799_3238_1_93 ec8799_3238_1_114) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3238_1_68 (nat_lit 0) (ec8799_3238_1_41 ec8799_3238_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_3238_1_159) (ec8799_3238_1_156 ec8799_3238_1_4 ec8799_3238_1_68 ec8799_3238_1_85 ec8799_3238_1_153) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_3238_1_159 ec8799_3238_1_93 ec8799_3238_1_114 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_3238_1_159 ec8799_3238_1_73 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_3238_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3238_1_39 (nat_lit 0) ec8799_3238_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_3238_1_159) (ec8799_3238_1_158 (nat_lit 1) ec8799_3238_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_3238_1_232) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_3238_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_3238_1_39) ec8799_3238_1_68 ec8799_3238_1_77 ec8799_3238_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_3238_1_159 ec8799_3238_1_39 ec8799_3238_1_66 (nat_lit 1000000) (ec8799_3238_1_156 (nat_lit 1) ec8799_3238_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_3238_1_232)) (ec8799_3238_1_158 ec8799_3238_1_4 ec8799_3238_1_68 ec8799_3238_1_85 ec8799_3238_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_3238_1_68 ec8799_3238_1_39 Bool.false (nat_lit 1000000) (nat_lit 0) ec8799_3238_1_35)))

private theorem ec8799_3238_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_25 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3238_1_68 (ec8799_3238_1_25 p) ec8799_3238_1_395 (ec8799_3238_1_82 p)

private theorem ec8799_3238_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_127 p) (ec8799_3238_1_130 p) ((ec8799_3238_1_103 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_25 p) (ec8799_3238_1_24 p) (ec8799_3238_1_397 p) (ec8799_3238_1_69 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec8799_3238_1_130 p) (ec8799_3238_1_127 p) (ec8799_3238_1_71 p))

private theorem ec8799_3238_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_19 u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_137 p (ec8799_3238_1_19 u) (ec8799_3238_1_402 p) (ec8799_3238_1_126 p u hu)

private theorem ec8799_3238_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_29 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3238_1_137 p (ec8799_3238_1_29 p) (ec8799_3238_1_402 p) (ec8799_3238_1_119 p (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1)

private theorem ec8799_3238_1_418 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)

private theorem ec8799_3238_1_419 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29080400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29080400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29080400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) d t :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)

private theorem ec8799_3238_1_420 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29080400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29080400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29080400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 d) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)

private theorem ec8799_3238_1_421 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29080400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29080400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29080400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 d) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)

private theorem ec8799_3238_1_422 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add k l) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_423 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_424 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_425 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_426 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add k l) Bool.true :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_427 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add k l) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_428 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add k l) (Bool.or s t) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_429 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_430 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add k l) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_431 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_3238_1_417 Bit ec_h1 p u n)

private theorem ec8799_3238_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_125 u)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ (ec8799_3238_1_147 p u).1 (ec8799_3238_1_405 p) ((ec8799_3238_1_99 u).1 (ec8799_3238_1_404 p u hu))

private theorem ec8799_3238_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_29 p) (ec8799_3238_1_123 u)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ (ec8799_3238_1_144 p u).1 (ec8799_3238_1_405 p) ((ec8799_3238_1_100 u).1 (ec8799_3238_1_404 p u hu))

private theorem ec8799_3238_1_437 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_186 (ec8799_3238_1_415 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_186 (ec8799_3238_1_134 p) (ec8799_3238_1_415 Bit ec_h1 p u n) (ec8799_3238_1_418 Bit ec_h1 p u n)

private theorem ec8799_3238_1_438 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_185 (ec8799_3238_1_413 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_185 (ec8799_3238_1_135 p) (ec8799_3238_1_413 Bit ec_h1 p u n) (ec8799_3238_1_437 Bit ec_h1 p u n)

private theorem ec8799_3238_1_439 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_42 u) ec8799_3238_1_251 → @LE.le Real Real.instLE (ec8799_3238_1_135 p) (ec8799_3238_1_42 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_279 ec8799_3238_1_251) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_422 Bit ec_h1 p u n (ec8799_3238_1_135 p) (ec8799_3238_1_42 u) ec8799_3238_1_279 ec8799_3238_1_251 (ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_185 (ec8799_3238_1_135 p) (ec8799_3238_1_413 Bit ec_h1 p u n) (ec8799_3238_1_437 Bit ec_h1 p u n))

private theorem ec8799_3238_1_440 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_184) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_184 (ec8799_3238_1_59 p) (ec8799_3238_1_412 Bit ec_h1 p u n) (ec8799_3238_1_438 Bit ec_h1 p u n)

private theorem ec8799_3238_1_441 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_184) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_184 (ec8799_3238_1_59 p) (ec8799_3238_1_412 Bit ec_h1 p u n) (ec8799_3238_1_438 Bit ec_h1 p u n)

private theorem ec8799_3238_1_442 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_184 (ec8799_3238_1_412 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_184 (ec8799_3238_1_59 p) (ec8799_3238_1_412 Bit ec_h1 p u n) (ec8799_3238_1_438 Bit ec_h1 p u n)

private theorem ec8799_3238_1_443 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_60 p) ec8799_3238_1_233 → @LE.le Real Real.instLE (ec8799_3238_1_59 p) (ec8799_3238_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_277 ec8799_3238_1_233) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_422 Bit ec_h1 p u n (ec8799_3238_1_59 p) (ec8799_3238_1_60 p) ec8799_3238_1_277 ec8799_3238_1_233 (ec8799_3238_1_440 Bit ec_h1 p u n)

private theorem ec8799_3238_1_444 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_183) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_183 ec8799_3238_1_81 (ec8799_3238_1_410 Bit ec_h1 p u n) (ec8799_3238_1_442 Bit ec_h1 p u n)

private theorem ec8799_3238_1_445 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_183 (ec8799_3238_1_410 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_183 ec8799_3238_1_81 (ec8799_3238_1_410 Bit ec_h1 p u n) (ec8799_3238_1_442 Bit ec_h1 p u n)

private theorem ec8799_3238_1_446 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_183) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_183 ec8799_3238_1_81 (ec8799_3238_1_410 Bit ec_h1 p u n) (ec8799_3238_1_442 Bit ec_h1 p u n)

private theorem ec8799_3238_1_447 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_59 p) ec8799_3238_1_278 → @LE.le Real Real.instLE ec8799_3238_1_81 (ec8799_3238_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_275 ec8799_3238_1_278) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_422 Bit ec_h1 p u n ec8799_3238_1_81 (ec8799_3238_1_59 p) ec8799_3238_1_275 ec8799_3238_1_278 (ec8799_3238_1_444 Bit ec_h1 p u n)

private theorem ec8799_3238_1_448 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_182 (ec8799_3238_1_409 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_182 (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_409 Bit ec_h1 p u n) (ec8799_3238_1_445 Bit ec_h1 p u n)

private theorem ec8799_3238_1_449 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_67 Bit ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_182) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_182 (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_409 Bit ec_h1 p u n) (ec8799_3238_1_445 Bit ec_h1 p u n)

private theorem ec8799_3238_1_450 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_67 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_182) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_182 (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_409 Bit ec_h1 p u n) (ec8799_3238_1_445 Bit ec_h1 p u n)

private theorem ec8799_3238_1_451 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_60 p) ec8799_3238_1_233 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p)) (Nat.add ec8799_3238_1_269 ec8799_3238_1_233) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_429 Bit ec_h1 p u n (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p) ec8799_3238_1_269 ec8799_3238_1_233 (ec8799_3238_1_449 Bit ec_h1 p u n)

private theorem ec8799_3238_1_452 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_134 p) ec8799_3238_1_281 → @LE.le Real Real.instLE (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_134 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_267 ec8799_3238_1_281) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_422 Bit ec_h1 p u n (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_134 p) ec8799_3238_1_267 ec8799_3238_1_281 (ec8799_3238_1_450 Bit ec_h1 p u n)

private theorem ec8799_3238_1_453 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_120 Bit ec_h1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_181) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_181 (ec8799_3238_1_120 Bit ec_h1 p) (ec8799_3238_1_407 Bit ec_h1 p u n) (ec8799_3238_1_448 Bit ec_h1 p u n)

private theorem ec8799_3238_1_454 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_120 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_181) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_181 (ec8799_3238_1_120 Bit ec_h1 p) (ec8799_3238_1_407 Bit ec_h1 p u n) (ec8799_3238_1_448 Bit ec_h1 p u n)

private theorem ec8799_3238_1_455 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_181 (ec8799_3238_1_407 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_181 (ec8799_3238_1_120 Bit ec_h1 p) (ec8799_3238_1_407 Bit ec_h1 p u n) (ec8799_3238_1_448 Bit ec_h1 p u n)

private theorem ec8799_3238_1_456 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p)) ec8799_3238_1_321 → @Eq Real (ec8799_3238_1_120 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_265 ec8799_3238_1_321) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_120 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p)) ec8799_3238_1_265 ec8799_3238_1_321 (ec8799_3238_1_453 Bit ec_h1 p u n)

private theorem ec8799_3238_1_457 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_132 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_179) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_179 (ec8799_3238_1_132 u) (ec8799_3238_1_406 Bit ec_h1 p u n) (ec8799_3238_1_455 Bit ec_h1 p u n)

private theorem ec8799_3238_1_458 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_132 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_179) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_179 (ec8799_3238_1_132 u) (ec8799_3238_1_406 Bit ec_h1 p u n) (ec8799_3238_1_455 Bit ec_h1 p u n)

private theorem ec8799_3238_1_459 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_179 (ec8799_3238_1_406 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_179 (ec8799_3238_1_132 u) (ec8799_3238_1_406 Bit ec_h1 p u n) (ec8799_3238_1_455 Bit ec_h1 p u n)

private theorem ec8799_3238_1_460 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Real Real.instLE (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_134 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_267 ec8799_3238_1_281) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_452 Bit ec_h1 p u n (ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_186 (ec8799_3238_1_134 p) (ec8799_3238_1_415 Bit ec_h1 p u n) (ec8799_3238_1_418 Bit ec_h1 p u n))

private theorem ec8799_3238_1_461 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_3238_1_42 u)) ec8799_3238_1_256 → @Eq Real (ec8799_3238_1_132 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_3238_1_42 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_262 ec8799_3238_1_256) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_132 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_3238_1_42 u)) ec8799_3238_1_262 ec8799_3238_1_256 (ec8799_3238_1_457 Bit ec_h1 p u n)

private theorem ec8799_3238_1_462 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_168 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_176) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_176 (ec8799_3238_1_168 p u) (ec8799_3238_1_403 Bit ec_h1 p u n) (ec8799_3238_1_459 Bit ec_h1 p u n)

private theorem ec8799_3238_1_463 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_176 (ec8799_3238_1_403 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_176 (ec8799_3238_1_168 p u) (ec8799_3238_1_403 Bit ec_h1 p u n) (ec8799_3238_1_459 Bit ec_h1 p u n)

private theorem ec8799_3238_1_464 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_168 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_176) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_176 (ec8799_3238_1_168 p u) (ec8799_3238_1_403 Bit ec_h1 p u n) (ec8799_3238_1_459 Bit ec_h1 p u n)

private theorem ec8799_3238_1_465 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Real Real.instLE ec8799_3238_1_81 (ec8799_3238_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_275 ec8799_3238_1_278) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_447 Bit ec_h1 p u n (ec8799_3238_1_441 Bit ec_h1 p u n)

private theorem ec8799_3238_1_466 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_18 ec8799_3238_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_168 p u) ec8799_3238_1_18) (Nat.add ec8799_3238_1_261 ec8799_3238_1_249) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_429 Bit ec_h1 p u n (ec8799_3238_1_168 p u) ec8799_3238_1_18 ec8799_3238_1_261 ec8799_3238_1_249 (ec8799_3238_1_464 Bit ec_h1 p u n)

private theorem ec8799_3238_1_467 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_72 p (ec8799_3238_1_132 u)) ec8799_3238_1_320 → @Eq Real (ec8799_3238_1_168 p u) (ec8799_3238_1_72 p (ec8799_3238_1_132 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_260 ec8799_3238_1_320) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_168 p u) (ec8799_3238_1_72 p (ec8799_3238_1_132 u)) ec8799_3238_1_260 ec8799_3238_1_320 (ec8799_3238_1_462 Bit ec_h1 p u n)

private theorem ec8799_3238_1_468 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_275 ec8799_3238_1_278) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_465 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec8799_3238_1_68 (ec8799_3238_1_25 p) (ec8799_3238_1_82 p) ec8799_3238_1_395)

private theorem ec8799_3238_1_469 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_107 Bit ec_h1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_175) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_175 (ec8799_3238_1_107 Bit ec_h1 p) (ec8799_3238_1_400 Bit ec_h1 p u n) (ec8799_3238_1_463 Bit ec_h1 p u n)

private theorem ec8799_3238_1_470 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_175 (ec8799_3238_1_400 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_175 (ec8799_3238_1_107 Bit ec_h1 p) (ec8799_3238_1_400 Bit ec_h1 p u n) (ec8799_3238_1_463 Bit ec_h1 p u n)

private theorem ec8799_3238_1_471 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_107 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_175) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_175 (ec8799_3238_1_107 Bit ec_h1 p) (ec8799_3238_1_400 Bit ec_h1 p u n) (ec8799_3238_1_463 Bit ec_h1 p u n)

private theorem ec8799_3238_1_472 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 127871)) ec8799_3238_1_346) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_346 Bool.false (nat_lit 127871) (ec8799_3238_1_468 Bit ec_h1 p u n)

private theorem ec8799_3238_1_473 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_120 Bit ec_h1 p) ec8799_3238_1_266 → @Eq Real (ec8799_3238_1_107 Bit ec_h1 p) (ec8799_3238_1_120 Bit ec_h1 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_257 ec8799_3238_1_266) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_107 Bit ec_h1 p) (ec8799_3238_1_120 Bit ec_h1 p) ec8799_3238_1_257 ec8799_3238_1_266 (ec8799_3238_1_469 Bit ec_h1 p u n)

private theorem ec8799_3238_1_474 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_173 (ec8799_3238_1_398 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_173 (ec8799_3238_1_145 Bit ec_h1 p n) (ec8799_3238_1_398 Bit ec_h1 p u n) (ec8799_3238_1_470 Bit ec_h1 p u n)

private theorem ec8799_3238_1_475 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_145 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_173) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_173 (ec8799_3238_1_145 Bit ec_h1 p n) (ec8799_3238_1_398 Bit ec_h1 p u n) (ec8799_3238_1_470 Bit ec_h1 p u n)

private theorem ec8799_3238_1_476 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_145 Bit ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_173) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_173 (ec8799_3238_1_145 Bit ec_h1 p n) (ec8799_3238_1_398 Bit ec_h1 p u n) (ec8799_3238_1_470 Bit ec_h1 p u n)

private theorem ec8799_3238_1_477 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_48 n (ec8799_3238_1_107 Bit ec_h1 p)) ec8799_3238_1_310 → @Eq Real (ec8799_3238_1_145 Bit ec_h1 p n) (ec8799_3238_1_48 n (ec8799_3238_1_107 Bit ec_h1 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_254 ec8799_3238_1_310) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_145 Bit ec_h1 p n) (ec8799_3238_1_48 n (ec8799_3238_1_107 Bit ec_h1 p)) ec8799_3238_1_254 ec8799_3238_1_310 (ec8799_3238_1_476 Bit ec_h1 p u n)

private theorem ec8799_3238_1_478 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_42 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_169) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_169 (ec8799_3238_1_42 u) (ec8799_3238_1_396 Bit ec_h1 p u n) (ec8799_3238_1_474 Bit ec_h1 p u n)

private theorem ec8799_3238_1_479 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_42 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_169) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_169 (ec8799_3238_1_42 u) (ec8799_3238_1_396 Bit ec_h1 p u n) (ec8799_3238_1_474 Bit ec_h1 p u n)

private theorem ec8799_3238_1_480 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_169 (ec8799_3238_1_396 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_169 (ec8799_3238_1_42 u) (ec8799_3238_1_396 Bit ec_h1 p u n) (ec8799_3238_1_474 Bit ec_h1 p u n)

private theorem ec8799_3238_1_481 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_3238_1_42 u)) (Nat.mul (nat_lit 2) ec8799_3238_1_251) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_423 Bit ec_h1 p u n (ec8799_3238_1_42 u) ec8799_3238_1_251 (nat_lit 2) (ec8799_3238_1_479 Bit ec_h1 p u n)

private theorem ec8799_3238_1_482 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec8799_3238_1_42 u))) (Nat.mul (nat_lit 10) ec8799_3238_1_250) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_424 Bit ec_h1 p u n (ec8799_3238_1_42 u) ec8799_3238_1_250 (nat_lit 10) (ec8799_3238_1_478 Bit ec_h1 p u n)

private theorem ec8799_3238_1_483 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_166 (ec8799_3238_1_392 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_166 ec8799_3238_1_18 (ec8799_3238_1_392 Bit ec_h1 p u n) (ec8799_3238_1_480 Bit ec_h1 p u n)

private theorem ec8799_3238_1_484 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_166) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_166 ec8799_3238_1_18 (ec8799_3238_1_392 Bit ec_h1 p u n) (ec8799_3238_1_480 Bit ec_h1 p u n)

private theorem ec8799_3238_1_485 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_166) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_166 ec8799_3238_1_18 (ec8799_3238_1_392 Bit ec_h1 p u n) (ec8799_3238_1_480 Bit ec_h1 p u n)

private theorem ec8799_3238_1_486 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_133 u) ec8799_3238_1_243 → @Eq Real (ec8799_3238_1_133 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec8799_3238_1_42 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_253 ec8799_3238_1_243) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec8799_3238_1_42 u)) (ec8799_3238_1_133 u) ec8799_3238_1_253 ec8799_3238_1_243 (ec8799_3238_1_482 Bit ec_h1 p u n)

private theorem ec8799_3238_1_487 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3238_1_18)) (Nat.mul (nat_lit 6) ec8799_3238_1_248) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_424 Bit ec_h1 p u n ec8799_3238_1_18 ec8799_3238_1_248 (nat_lit 6) (ec8799_3238_1_484 Bit ec_h1 p u n)

private theorem ec8799_3238_1_488 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_164 (ec8799_3238_1_390 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_164 (ec8799_3238_1_192 p u) (ec8799_3238_1_390 Bit ec_h1 p u n) (ec8799_3238_1_483 Bit ec_h1 p u n)

private theorem ec8799_3238_1_489 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_192 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_164) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_164 (ec8799_3238_1_192 p u) (ec8799_3238_1_390 Bit ec_h1 p u n) (ec8799_3238_1_483 Bit ec_h1 p u n)

private theorem ec8799_3238_1_490 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_192 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_164) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_164 (ec8799_3238_1_192 p u) (ec8799_3238_1_390 Bit ec_h1 p u n) (ec8799_3238_1_483 Bit ec_h1 p u n)

private theorem ec8799_3238_1_491 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_17) ec8799_3238_1_201 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3238_1_37 ec8799_3238_1_17)) (Nat.add ec8799_3238_1_252 ec8799_3238_1_201) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_431 Bit ec_h1 p u n ec8799_3238_1_37 ec8799_3238_1_17 ec8799_3238_1_252 ec8799_3238_1_201 (ec8799_3238_1_487 Bit ec_h1 p u n)

private theorem ec8799_3238_1_492 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_18 ec8799_3238_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_192 p u) ec8799_3238_1_18) (Nat.add ec8799_3238_1_246 ec8799_3238_1_249) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_429 Bit ec_h1 p u n (ec8799_3238_1_192 p u) ec8799_3238_1_18 ec8799_3238_1_246 ec8799_3238_1_249 (ec8799_3238_1_489 Bit ec_h1 p u n)

private theorem ec8799_3238_1_493 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_168 p u) ec8799_3238_1_18) ec8799_3238_1_322 → @Eq Real (ec8799_3238_1_192 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_168 p u) ec8799_3238_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_245 ec8799_3238_1_322) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_192 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_168 p u) ec8799_3238_1_18) ec8799_3238_1_245 ec8799_3238_1_322 (ec8799_3238_1_490 Bit ec_h1 p u n)

private theorem ec8799_3238_1_494 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_133 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_155) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_155 (ec8799_3238_1_133 u) (ec8799_3238_1_389 Bit ec_h1 p u n) (ec8799_3238_1_488 Bit ec_h1 p u n)

private theorem ec8799_3238_1_495 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_155 (ec8799_3238_1_389 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_155 (ec8799_3238_1_133 u) (ec8799_3238_1_389 Bit ec_h1 p u n) (ec8799_3238_1_488 Bit ec_h1 p u n)

private theorem ec8799_3238_1_496 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_133 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_155) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_155 (ec8799_3238_1_133 u) (ec8799_3238_1_389 Bit ec_h1 p u n) (ec8799_3238_1_488 Bit ec_h1 p u n)

private theorem ec8799_3238_1_497 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_148) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_148 (ec8799_3238_1_63 p) (ec8799_3238_1_387 Bit ec_h1 p u n) (ec8799_3238_1_495 Bit ec_h1 p u n)

private theorem ec8799_3238_1_498 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_63 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_148) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_148 (ec8799_3238_1_63 p) (ec8799_3238_1_387 Bit ec_h1 p u n) (ec8799_3238_1_495 Bit ec_h1 p u n)

private theorem ec8799_3238_1_499 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_148 (ec8799_3238_1_387 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_148 (ec8799_3238_1_63 p) (ec8799_3238_1_387 Bit ec_h1 p u n) (ec8799_3238_1_495 Bit ec_h1 p u n)

private theorem ec8799_3238_1_500 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Real Real.instLE (ec8799_3238_1_135 p) (ec8799_3238_1_42 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_279 ec8799_3238_1_251) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_439 Bit ec_h1 p u n (ec8799_3238_1_479 Bit ec_h1 p u n)

private theorem ec8799_3238_1_501 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_279 ec8799_3238_1_251) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_500 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3238_1_130 p) (ec8799_3238_1_19 u) (ec8799_3238_1_126 p u hu) (ec8799_3238_1_402 p))

private theorem ec8799_3238_1_502 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_133 u)) ec8799_3238_1_242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_63 p) (ec8799_3238_1_133 u))) (Nat.add ec8799_3238_1_241 ec8799_3238_1_242) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_431 Bit ec_h1 p u n (ec8799_3238_1_63 p) (ec8799_3238_1_133 u) ec8799_3238_1_241 ec8799_3238_1_242 (ec8799_3238_1_498 Bit ec_h1 p u n)

private theorem ec8799_3238_1_503 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_132 u) ec8799_3238_1_263 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_63 p) (ec8799_3238_1_132 u)) (Nat.add ec8799_3238_1_240 ec8799_3238_1_263) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_429 Bit ec_h1 p u n (ec8799_3238_1_63 p) (ec8799_3238_1_132 u) ec8799_3238_1_240 ec8799_3238_1_263 (ec8799_3238_1_497 Bit ec_h1 p u n)

private theorem ec8799_3238_1_504 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_139 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_143) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_143 (ec8799_3238_1_139 p) (ec8799_3238_1_386 Bit ec_h1 p u n) (ec8799_3238_1_499 Bit ec_h1 p u n)

private theorem ec8799_3238_1_505 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_143) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_143 (ec8799_3238_1_139 p) (ec8799_3238_1_386 Bit ec_h1 p u n) (ec8799_3238_1_499 Bit ec_h1 p u n)

private theorem ec8799_3238_1_506 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_143 (ec8799_3238_1_386 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_143 (ec8799_3238_1_139 p) (ec8799_3238_1_386 Bit ec_h1 p u n) (ec8799_3238_1_499 Bit ec_h1 p u n)

private theorem ec8799_3238_1_507 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 255)) ec8799_3238_1_336) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_336 Bool.false (nat_lit 255) (ec8799_3238_1_501 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_508 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3238_1_60 p)) ec8799_3238_1_237 → @Eq Real (ec8799_3238_1_139 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3238_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_236 ec8799_3238_1_237) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_139 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3238_1_60 p)) ec8799_3238_1_236 ec8799_3238_1_237 (ec8799_3238_1_505 Bit ec_h1 p u n)

private theorem ec8799_3238_1_509 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_141) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_141 (ec8799_3238_1_60 p) (ec8799_3238_1_384 Bit ec_h1 p u n) (ec8799_3238_1_506 Bit ec_h1 p u n)

private theorem ec8799_3238_1_510 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_141 (ec8799_3238_1_384 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_141 (ec8799_3238_1_60 p) (ec8799_3238_1_384 Bit ec_h1 p u n) (ec8799_3238_1_506 Bit ec_h1 p u n)

private theorem ec8799_3238_1_511 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_60 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_141) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_141 (ec8799_3238_1_60 p) (ec8799_3238_1_384 Bit ec_h1 p u n) (ec8799_3238_1_506 Bit ec_h1 p u n)

private theorem ec8799_3238_1_512 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3238_1_60 p)) (Nat.mul (nat_lit 3) ec8799_3238_1_233) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_423 Bit ec_h1 p u n (ec8799_3238_1_60 p) ec8799_3238_1_233 (nat_lit 3) (ec8799_3238_1_509 Bit ec_h1 p u n)

private theorem ec8799_3238_1_513 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3238_1_60 p))) (Nat.mul (nat_lit 500) ec8799_3238_1_234) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_424 Bit ec_h1 p u n (ec8799_3238_1_60 p) ec8799_3238_1_234 (nat_lit 500) (ec8799_3238_1_511 Bit ec_h1 p u n)

private theorem ec8799_3238_1_514 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_131) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_131 (ec8799_3238_1_138 p) (ec8799_3238_1_379 Bit ec_h1 p u n) (ec8799_3238_1_510 Bit ec_h1 p u n)

private theorem ec8799_3238_1_515 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_131) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_131 (ec8799_3238_1_138 p) (ec8799_3238_1_379 Bit ec_h1 p u n) (ec8799_3238_1_510 Bit ec_h1 p u n)

private theorem ec8799_3238_1_516 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_131 (ec8799_3238_1_379 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_131 (ec8799_3238_1_138 p) (ec8799_3238_1_379 Bit ec_h1 p u n) (ec8799_3238_1_510 Bit ec_h1 p u n)

private theorem ec8799_3238_1_517 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_107 Bit ec_h1 p) (ec8799_3238_1_120 Bit ec_h1 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_257 ec8799_3238_1_266) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_473 Bit ec_h1 p u n (ec8799_3238_1_454 Bit ec_h1 p u n)

private theorem ec8799_3238_1_518 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_257 ec8799_3238_1_266) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_517 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3238_1_101 Bit ec_h1 p) (ec8799_3238_1_109 Bit ec_h1 p) (ec8799_3238_1_40 Bit ec_h1 p))

private theorem ec8799_3238_1_519 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_138 p) ec8799_3238_1_231 → @Eq Real (ec8799_3238_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3238_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_235 ec8799_3238_1_231) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3238_1_60 p)) (ec8799_3238_1_138 p) ec8799_3238_1_235 ec8799_3238_1_231 (ec8799_3238_1_513 Bit ec_h1 p u n)

private theorem ec8799_3238_1_520 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_135 p) ec8799_3238_1_280 → @Eq Real (ec8799_3238_1_135 p) (ec8799_3238_1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_230 ec8799_3238_1_280) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (ec8799_3238_1_138 p) (ec8799_3238_1_135 p) ec8799_3238_1_230 ec8799_3238_1_280 (ec8799_3238_1_515 Bit ec_h1 p u n)

private theorem ec8799_3238_1_521 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_221 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_124) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_124 (ec8799_3238_1_221 p u) (ec8799_3238_1_371 Bit ec_h1 p u n) (ec8799_3238_1_516 Bit ec_h1 p u n)

private theorem ec8799_3238_1_522 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_221 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_124) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_124 (ec8799_3238_1_221 p u) (ec8799_3238_1_371 Bit ec_h1 p u n) (ec8799_3238_1_516 Bit ec_h1 p u n)

private theorem ec8799_3238_1_523 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_124 (ec8799_3238_1_371 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_124 (ec8799_3238_1_221 p u) (ec8799_3238_1_371 Bit ec_h1 p u n) (ec8799_3238_1_516 Bit ec_h1 p u n)

private theorem ec8799_3238_1_524 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_333) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_333 Bool.false (nat_lit 31) (ec8799_3238_1_518 Bit ec_h1 p u n)

private theorem ec8799_3238_1_525 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_134 p) (ec8799_3238_1_139 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_282 ec8799_3238_1_238) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_134 p) (ec8799_3238_1_139 p) ec8799_3238_1_282 ec8799_3238_1_238 (ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_186 (ec8799_3238_1_134 p) (ec8799_3238_1_415 Bit ec_h1 p u n) (ec8799_3238_1_418 Bit ec_h1 p u n)) (ec8799_3238_1_504 Bit ec_h1 p u n)

private theorem ec8799_3238_1_526 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_282 ec8799_3238_1_238) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_525 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3238_1_129 p) (ec8799_3238_1_128 p) (ec8799_3238_1_1 p ec8799_3238_1_33))

private theorem ec8799_3238_1_527 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_165 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_115) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_115 (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_367 Bit ec_h1 p u n) (ec8799_3238_1_523 Bit ec_h1 p u n)

private theorem ec8799_3238_1_528 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_115 (ec8799_3238_1_367 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_115 (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_367 Bit ec_h1 p u n) (ec8799_3238_1_523 Bit ec_h1 p u n)

private theorem ec8799_3238_1_529 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_165 Bit ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_115) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_115 (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_367 Bit ec_h1 p u n) (ec8799_3238_1_523 Bit ec_h1 p u n)

private theorem ec8799_3238_1_530 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_192 p u) ec8799_3238_1_18) ec8799_3238_1_317 → @Eq Real (ec8799_3238_1_221 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_192 p u) ec8799_3238_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_227 ec8799_3238_1_317) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_221 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_192 p u) ec8799_3238_1_18) ec8799_3238_1_227 ec8799_3238_1_317 (ec8799_3238_1_522 Bit ec_h1 p u n)

private theorem ec8799_3238_1_531 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_329) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_329 Bool.false (nat_lit 31) (ec8799_3238_1_526 Bit ec_h1 p u n)

private theorem ec8799_3238_1_532 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_335 ec8799_3238_1_331) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_335 ec8799_3238_1_331 Bool.false Bool.false (ec8799_3238_1_524 Bit ec_h1 p u n)

private theorem ec8799_3238_1_533 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_145 Bit ec_h1 p n) ec8799_3238_1_255 → @Eq Real (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_145 Bit ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_226 ec8799_3238_1_255) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_145 Bit ec_h1 p n) ec8799_3238_1_226 ec8799_3238_1_255 (ec8799_3238_1_529 Bit ec_h1 p u n)

private theorem ec8799_3238_1_534 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_221 p u) ec8799_3238_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u)) (Nat.add ec8799_3238_1_225 ec8799_3238_1_229) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_429 Bit ec_h1 p u n (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u) ec8799_3238_1_225 ec8799_3238_1_229 (ec8799_3238_1_527 Bit ec_h1 p u n)

private theorem ec8799_3238_1_535 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_106 (ec8799_3238_1_330 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_106 (ec8799_3238_1_285 Bit ec_h1 p u n) (ec8799_3238_1_330 p u n) (ec8799_3238_1_528 Bit ec_h1 p u n)

private theorem ec8799_3238_1_536 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_285 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_106) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_106 (ec8799_3238_1_285 Bit ec_h1 p u n) (ec8799_3238_1_330 p u n) (ec8799_3238_1_528 Bit ec_h1 p u n)

private theorem ec8799_3238_1_537 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_285 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_106) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_106 (ec8799_3238_1_285 Bit ec_h1 p u n) (ec8799_3238_1_330 p u n) (ec8799_3238_1_528 Bit ec_h1 p u n)

private theorem ec8799_3238_1_538 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_102 (ec8799_3238_1_302 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_102 (ec8799_3238_1_167 p u) (ec8799_3238_1_302 p u n) (ec8799_3238_1_535 Bit ec_h1 p u n)

private theorem ec8799_3238_1_539 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_167 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_102) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_102 (ec8799_3238_1_167 p u) (ec8799_3238_1_302 p u n) (ec8799_3238_1_535 Bit ec_h1 p u n)

private theorem ec8799_3238_1_540 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_167 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_102) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_102 (ec8799_3238_1_167 p u) (ec8799_3238_1_302 p u n) (ec8799_3238_1_535 Bit ec_h1 p u n)

private theorem ec8799_3238_1_541 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u)) ec8799_3238_1_303 → @Eq Real (ec8799_3238_1_285 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_223 ec8799_3238_1_303) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_430 Bit ec_h1 p u n (ec8799_3238_1_285 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u)) ec8799_3238_1_223 ec8799_3238_1_303 (ec8799_3238_1_536 Bit ec_h1 p u n)

private theorem ec8799_3238_1_542 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_95 (ec8799_3238_1_289 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_95 (ec8799_3238_1_38 n) (ec8799_3238_1_289 p u n) (ec8799_3238_1_538 Bit ec_h1 p u n)

private theorem ec8799_3238_1_543 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_38 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_95) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_95 (ec8799_3238_1_38 n) (ec8799_3238_1_289 p u n) (ec8799_3238_1_538 Bit ec_h1 p u n)

private theorem ec8799_3238_1_544 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_38 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_95) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_95 (ec8799_3238_1_38 n) (ec8799_3238_1_289 p u n) (ec8799_3238_1_538 Bit ec_h1 p u n)

private theorem ec8799_3238_1_545 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_135 p) (ec8799_3238_1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_230 ec8799_3238_1_280) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_520 Bit ec_h1 p u n (ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_185 (ec8799_3238_1_135 p) (ec8799_3238_1_413 Bit ec_h1 p u n) (ec8799_3238_1_437 Bit ec_h1 p u n))

private theorem ec8799_3238_1_546 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_230 ec8799_3238_1_280) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_545 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3238_1_130 p) (ec8799_3238_1_127 p) (ec8799_3238_1_71 p))

private theorem ec8799_3238_1_547 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_132 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_3238_1_42 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_262 ec8799_3238_1_256) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_461 Bit ec_h1 p u n (ec8799_3238_1_481 Bit ec_h1 p u n)

private theorem ec8799_3238_1_548 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_262 ec8799_3238_1_256) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_547 Bit ec_h1 p u n (ec8799_3238_1_100 u).2.1

private theorem ec8799_3238_1_549 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Real Real.instLE (ec8799_3238_1_59 p) (ec8799_3238_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_277 ec8799_3238_1_233) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_443 Bit ec_h1 p u n (ec8799_3238_1_509 Bit ec_h1 p u n)

private theorem ec8799_3238_1_550 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (ec8799_3238_1_180 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_88) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_88 (ec8799_3238_1_180 p u n) ec8799_3238_1_220 (ec8799_3238_1_542 Bit ec_h1 p u n)

private theorem ec8799_3238_1_551 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_180 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_88) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_88 (ec8799_3238_1_180 p u n) ec8799_3238_1_220 (ec8799_3238_1_542 Bit ec_h1 p u n)

private theorem ec8799_3238_1_552 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_88 ec8799_3238_1_220 :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_88 (ec8799_3238_1_180 p u n) ec8799_3238_1_220 (ec8799_3238_1_542 Bit ec_h1 p u n)

private theorem ec8799_3238_1_553 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3238_1_167 p u)) ec8799_3238_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_38 n) (ec8799_3238_1_167 p u))) (Nat.add ec8799_3238_1_213 ec8799_3238_1_218) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_431 Bit ec_h1 p u n (ec8799_3238_1_38 n) (ec8799_3238_1_167 p u) ec8799_3238_1_213 ec8799_3238_1_218 (ec8799_3238_1_544 Bit ec_h1 p u n)

private theorem ec8799_3238_1_554 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_277 ec8799_3238_1_233) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_549 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3238_1_25 p) (ec8799_3238_1_24 p) (ec8799_3238_1_69 p) (ec8799_3238_1_397 p))

private theorem ec8799_3238_1_555 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_107 Bit ec_h1 p) ec8799_3238_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_38 n) (ec8799_3238_1_107 Bit ec_h1 p)) (Nat.add ec8799_3238_1_214 ec8799_3238_1_258) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_429 Bit ec_h1 p u n (ec8799_3238_1_38 n) (ec8799_3238_1_107 Bit ec_h1 p) ec8799_3238_1_214 ec8799_3238_1_258 (ec8799_3238_1_543 Bit ec_h1 p u n)

private theorem ec8799_3238_1_556 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 255)) ec8799_3238_1_325) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_325 Bool.false (nat_lit 255) (ec8799_3238_1_546 Bit ec_h1 p u n)

private theorem ec8799_3238_1_557 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_328) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_328 Bool.false (nat_lit 31) (ec8799_3238_1_548 Bit ec_h1 p u n)

private theorem ec8799_3238_1_558 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_76) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_76 ec8799_3238_1_20 ec8799_3238_1_196 (ec8799_3238_1_552 Bit ec_h1 p u n)

private theorem ec8799_3238_1_559 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_76 ec8799_3238_1_196 :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_76 ec8799_3238_1_20 ec8799_3238_1_196 (ec8799_3238_1_552 Bit ec_h1 p u n)

private theorem ec8799_3238_1_560 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_76) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_76 ec8799_3238_1_20 ec8799_3238_1_196 (ec8799_3238_1_552 Bit ec_h1 p u n)

private theorem ec8799_3238_1_561 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 127871)) ec8799_3238_1_324) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_324 Bool.false (nat_lit 127871) (ec8799_3238_1_554 Bit ec_h1 p u n)

private theorem ec8799_3238_1_562 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_285 Bit ec_h1 p u n) ec8799_3238_1_224 → @LT.lt Real Real.instLT (ec8799_3238_1_180 p u n) (ec8799_3238_1_285 Bit ec_h1 p u n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_209 ec8799_3238_1_224) Bool.true :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_426 Bit ec_h1 p u n (ec8799_3238_1_180 p u n) (ec8799_3238_1_285 Bit ec_h1 p u n) ec8799_3238_1_209 ec8799_3238_1_224 (ec8799_3238_1_551 Bit ec_h1 p u n)

private theorem ec8799_3238_1_563 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_168 p u) ec8799_3238_1_18) (Nat.add ec8799_3238_1_261 ec8799_3238_1_249) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_466 Bit ec_h1 p u n (ec8799_3238_1_485 Bit ec_h1 p u n)

private theorem ec8799_3238_1_564 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_326 ec8799_3238_1_332) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_326 ec8799_3238_1_332 Bool.false Bool.false (ec8799_3238_1_556 Bit ec_h1 p u n)

private theorem ec8799_3238_1_565 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_50) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_50 ec8799_3238_1_122 ec8799_3238_1_157 (ec8799_3238_1_559 Bit ec_h1 p u n)

private theorem ec8799_3238_1_566 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_50 ec8799_3238_1_157 :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_50 ec8799_3238_1_122 ec8799_3238_1_157 (ec8799_3238_1_559 Bit ec_h1 p u n)

private theorem ec8799_3238_1_567 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_50) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_50 ec8799_3238_1_122 ec8799_3238_1_157 (ec8799_3238_1_559 Bit ec_h1 p u n)

private theorem ec8799_3238_1_568 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3238_1_20) (Nat.mul (nat_lit 256) ec8799_3238_1_206) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_423 Bit ec_h1 p u n ec8799_3238_1_20 ec8799_3238_1_206 (nat_lit 256) (ec8799_3238_1_560 Bit ec_h1 p u n)

private theorem ec8799_3238_1_569 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3238_1_20)) (Nat.mul (nat_lit 6) ec8799_3238_1_207) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_424 Bit ec_h1 p u n ec8799_3238_1_20 ec8799_3238_1_207 (nat_lit 6) (ec8799_3238_1_558 Bit ec_h1 p u n)

private theorem ec8799_3238_1_570 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_327 ec8799_3238_1_341) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_327 ec8799_3238_1_341 Bool.false Bool.false (ec8799_3238_1_561 Bit ec_h1 p u n)

private theorem ec8799_3238_1_571 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_32) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_32 ec8799_3238_1_17 ec8799_3238_1_118 (ec8799_3238_1_566 Bit ec_h1 p u n)

private theorem ec8799_3238_1_572 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_32) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_32 ec8799_3238_1_17 ec8799_3238_1_118 (ec8799_3238_1_566 Bit ec_h1 p u n)

private theorem ec8799_3238_1_573 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_32 ec8799_3238_1_118 :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_32 ec8799_3238_1_17 ec8799_3238_1_118 (ec8799_3238_1_566 Bit ec_h1 p u n)

private theorem ec8799_3238_1_574 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p)) (Nat.add ec8799_3238_1_269 ec8799_3238_1_233) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_451 Bit ec_h1 p u n (ec8799_3238_1_509 Bit ec_h1 p u n)

private theorem ec8799_3238_1_575 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3238_1_122)) (Nat.mul (nat_lit 594) ec8799_3238_1_205) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_424 Bit ec_h1 p u n ec8799_3238_1_122 ec8799_3238_1_205 (nat_lit 594) (ec8799_3238_1_565 Bit ec_h1 p u n)

private theorem ec8799_3238_1_576 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_17 ec8799_3238_1_202 → @Eq Real ec8799_3238_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3238_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_211 ec8799_3238_1_202) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3238_1_20) ec8799_3238_1_17 ec8799_3238_1_211 ec8799_3238_1_202 (ec8799_3238_1_569 Bit ec_h1 p u n)

private theorem ec8799_3238_1_577 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_18 ec8799_3238_1_249 → @Eq Real ec8799_3238_1_18 ec8799_3238_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_205 ec8799_3238_1_249) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n ec8799_3238_1_122 ec8799_3238_1_18 ec8799_3238_1_205 ec8799_3238_1_249 (ec8799_3238_1_565 Bit ec_h1 p u n)

private theorem ec8799_3238_1_578 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_63 p) (ec8799_3238_1_132 u)) (Nat.add ec8799_3238_1_240 ec8799_3238_1_263) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_503 Bit ec_h1 p u n (ec8799_3238_1_458 Bit ec_h1 p u n)

private theorem ec8799_3238_1_579 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 ec8799_3238_1_3) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n ec8799_3238_1_3 ec8799_3238_1_14 ec8799_3238_1_84 (ec8799_3238_1_573 Bit ec_h1 p u n)

private theorem ec8799_3238_1_580 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) ec8799_3238_1_3 ec8799_3238_1_84 :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_419 Bit ec_h1 p u n ec8799_3238_1_3 ec8799_3238_1_14 ec8799_3238_1_84 (ec8799_3238_1_573 Bit ec_h1 p u n)

private theorem ec8799_3238_1_581 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 ec8799_3238_1_3) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n ec8799_3238_1_3 ec8799_3238_1_14 ec8799_3238_1_84 (ec8799_3238_1_573 Bit ec_h1 p u n)

private theorem ec8799_3238_1_582 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3238_1_20) ec8799_3238_1_212 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3238_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3238_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_208 ec8799_3238_1_212) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_422 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3238_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3238_1_20) ec8799_3238_1_208 ec8799_3238_1_212 (ec8799_3238_1_575 Bit ec_h1 p u n)

private theorem ec8799_3238_1_583 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) ec8799_3238_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_188 (nat_lit 1)) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_421 Bit ec_h1 p u n (nat_lit 1) ec8799_3238_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29080400)) (ec8799_3238_1_580 Bit ec_h1 p u n)

private theorem ec8799_3238_1_584 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3238_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_188 (nat_lit 1)) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_420 Bit ec_h1 p u n (nat_lit 1) ec8799_3238_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29080400)) (ec8799_3238_1_580 Bit ec_h1 p u n)

private theorem ec8799_3238_1_585 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_81 ec8799_3238_1_274 → @Eq Real ec8799_3238_1_81 ec8799_3238_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_198 ec8799_3238_1_274) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n ec8799_3238_1_14 ec8799_3238_1_81 ec8799_3238_1_198 ec8799_3238_1_274 (ec8799_3238_1_579 Bit ec_h1 p u n)

private theorem ec8799_3238_1_586 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_122 ec8799_3238_1_204 → @Eq Real ec8799_3238_1_122 ec8799_3238_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_195 ec8799_3238_1_204) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n ec8799_3238_1_39 ec8799_3238_1_122 ec8799_3238_1_195 ec8799_3238_1_204 (ec8799_3238_1_584 Bit ec_h1 p u n)

private theorem ec8799_3238_1_587 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3238_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add (nat_lit 0) ec8799_3238_1_193) Bool.true :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_426 Bit ec_h1 p u n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3238_1_39 (nat_lit 0) ec8799_3238_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_3238_1_417 Bit ec_h1 p u n)) (ec8799_3238_1_583 Bit ec_h1 p u n)

private theorem ec8799_3238_1_588 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add (nat_lit 0) ec8799_3238_1_193) Bool.true :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_587 Bit ec_h1 p u n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec8799_3238_1_589 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 2547385)) ec8799_3238_1_197) Bool.true :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_197 Bool.true (nat_lit 2547385) (ec8799_3238_1_588 Bit ec_h1 p u n)

private theorem ec8799_3238_1_590 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_192 p u) ec8799_3238_1_18) (Nat.add ec8799_3238_1_246 ec8799_3238_1_249) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_492 Bit ec_h1 p u n (ec8799_3238_1_485 Bit ec_h1 p u n)

private theorem ec8799_3238_1_591 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_288 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_203 ec8799_3238_1_288) (Bool.or Bool.true Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_203 ec8799_3238_1_288 Bool.true Bool.false (ec8799_3238_1_589 Bit ec_h1 p u n)

private theorem ec8799_3238_1_592 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_133 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec8799_3238_1_42 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_253 ec8799_3238_1_243) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_486 Bit ec_h1 p u n (ec8799_3238_1_494 Bit ec_h1 p u n)

private theorem ec8799_3238_1_593 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_253 ec8799_3238_1_243) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_592 Bit ec_h1 p u n (ec8799_3238_1_99 u).2.1

private theorem ec8799_3238_1_594 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_318) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_318 Bool.false (nat_lit 31) (ec8799_3238_1_593 Bit ec_h1 p u n)

private theorem ec8799_3238_1_595 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_319 ec8799_3238_1_306) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_319 ec8799_3238_1_306 Bool.false Bool.false (ec8799_3238_1_594 Bit ec_h1 p u n)

private theorem ec8799_3238_1_596 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real ec8799_3238_1_81 ec8799_3238_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_198 ec8799_3238_1_274) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_585 Bit ec_h1 p u n (ec8799_3238_1_446 Bit ec_h1 p u n)

private theorem ec8799_3238_1_597 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_198 ec8799_3238_1_274) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_596 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec8799_3238_1_68 Bool.false (nat_lit 1000000) (nat_lit 1) ec8799_3238_1_35)

private theorem ec8799_3238_1_598 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_63 p) (ec8799_3238_1_133 u))) (Nat.add ec8799_3238_1_241 ec8799_3238_1_242) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_502 Bit ec_h1 p u n (ec8799_3238_1_496 Bit ec_h1 p u n)

private theorem ec8799_3238_1_599 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 127871)) ec8799_3238_1_311) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_311 Bool.false (nat_lit 127871) (ec8799_3238_1_597 Bit ec_h1 p u n)

private theorem ec8799_3238_1_600 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_145 Bit ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_226 ec8799_3238_1_255) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_533 Bit ec_h1 p u n (ec8799_3238_1_475 Bit ec_h1 p u n)

private theorem ec8799_3238_1_601 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_226 ec8799_3238_1_255) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_600 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3238_1_154 Bit ec_h1 p n) (ec8799_3238_1_142 Bit ec_h1 p n) (ec8799_3238_1_97 Bit ec_h1 p n))

private theorem ec8799_3238_1_602 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_167 p u) ec8799_3238_1_217 → @Eq Real (ec8799_3238_1_167 p u) (ec8799_3238_1_72 p (ec8799_3238_1_133 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_315 ec8799_3238_1_217) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (ec8799_3238_1_72 p (ec8799_3238_1_133 u)) (ec8799_3238_1_167 p u) ec8799_3238_1_315 ec8799_3238_1_217 (ec8799_3238_1_598 Bit ec_h1 p u n)

private theorem ec8799_3238_1_603 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_312 ec8799_3238_1_350) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_312 ec8799_3238_1_350 Bool.false Bool.false (ec8799_3238_1_599 Bit ec_h1 p u n)

private theorem ec8799_3238_1_604 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_120 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_67 Bit ec_h1) (ec8799_3238_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_265 ec8799_3238_1_321) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_456 Bit ec_h1 p u n (ec8799_3238_1_574 Bit ec_h1 p u n)

private theorem ec8799_3238_1_605 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_314) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_314 Bool.false (nat_lit 31) (ec8799_3238_1_601 Bit ec_h1 p u n)

private theorem ec8799_3238_1_606 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_38 n) (ec8799_3238_1_107 Bit ec_h1 p)) (Nat.add ec8799_3238_1_214 ec8799_3238_1_258) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_555 Bit ec_h1 p u n (ec8799_3238_1_471 Bit ec_h1 p u n)

private theorem ec8799_3238_1_607 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_316 ec8799_3238_1_369) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_316 ec8799_3238_1_369 Bool.false Bool.false (ec8799_3238_1_605 Bit ec_h1 p u n)

private theorem ec8799_3238_1_608 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_168 p u) (ec8799_3238_1_72 p (ec8799_3238_1_132 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_260 ec8799_3238_1_320) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_467 Bit ec_h1 p u n (ec8799_3238_1_578 Bit ec_h1 p u n)

private theorem ec8799_3238_1_609 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_139 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3238_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_236 ec8799_3238_1_237) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_508 Bit ec_h1 p u n (ec8799_3238_1_512 Bit ec_h1 p u n)

private theorem ec8799_3238_1_610 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_236 ec8799_3238_1_237) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_609 Bit ec_h1 p u n (ec8799_3238_1_56 p ec8799_3238_1_33 ((by decide +kernel))).2.2.1

private theorem ec8799_3238_1_611 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_260 ec8799_3238_1_320) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_608 Bit ec_h1 p u n ((ec8799_3238_1_152 p u).2.2.2.2.2.2.1 (ec8799_3238_1_434 p u hu))

private theorem ec8799_3238_1_612 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_309) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_309 Bool.false (nat_lit 31) (ec8799_3238_1_610 Bit ec_h1 p u n)

private theorem ec8799_3238_1_613 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_362) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_362 Bool.false (nat_lit 31) (ec8799_3238_1_611 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_614 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3238_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_235 ec8799_3238_1_231) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_519 Bit ec_h1 p u n (ec8799_3238_1_514 Bit ec_h1 p u n)

private theorem ec8799_3238_1_615 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_235 ec8799_3238_1_231) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_614 Bit ec_h1 p u n (ec8799_3238_1_103 p).2.1

private theorem ec8799_3238_1_616 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_301 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_363 ec8799_3238_1_301) (Bool.or Bool.false Bool.true) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_363 ec8799_3238_1_301 Bool.false Bool.true (ec8799_3238_1_613 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_617 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real ec8799_3238_1_18 ec8799_3238_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_205 ec8799_3238_1_249) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_577 Bit ec_h1 p u n (ec8799_3238_1_485 Bit ec_h1 p u n)

private theorem ec8799_3238_1_618 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_205 ec8799_3238_1_249) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_617 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec8799_3238_1_619 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 255)) ec8799_3238_1_307) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_307 Bool.false (nat_lit 255) (ec8799_3238_1_615 Bit ec_h1 p u n)

private theorem ec8799_3238_1_620 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_192 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_168 p u) ec8799_3238_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_245 ec8799_3238_1_322) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_493 Bit ec_h1 p u n (ec8799_3238_1_563 Bit ec_h1 p u n)

private theorem ec8799_3238_1_621 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 767167)) ec8799_3238_1_304) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_304 Bool.false (nat_lit 767167) (ec8799_3238_1_618 Bit ec_h1 p u n)

private theorem ec8799_3238_1_622 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_308 ec8799_3238_1_313) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_308 ec8799_3238_1_313 Bool.false Bool.false (ec8799_3238_1_619 Bit ec_h1 p u n)

private theorem ec8799_3238_1_623 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3238_1_37 ec8799_3238_1_17)) (Nat.add ec8799_3238_1_252 ec8799_3238_1_201) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_491 Bit ec_h1 p u n (ec8799_3238_1_572 Bit ec_h1 p u n)

private theorem ec8799_3238_1_624 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_245 ec8799_3238_1_322) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_620 Bit ec_h1 p u n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec8799_3238_1_189 p u) (ec8799_3238_1_163 p u) Bool.false (nat_lit 2) (nat_lit 1) (ec8799_3238_1_187 p u) ((by decide +kernel))).1 (ec8799_3238_1_434 p u hu))

private theorem ec8799_3238_1_625 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u)) (Nat.add ec8799_3238_1_225 ec8799_3238_1_229) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_534 Bit ec_h1 p u n (ec8799_3238_1_521 Bit ec_h1 p u n)

private theorem ec8799_3238_1_626 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_14 ec8799_3238_1_199 → @Eq Real ec8799_3238_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3238_1_37 ec8799_3238_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_305 ec8799_3238_1_199) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3238_1_37 ec8799_3238_1_17) ec8799_3238_1_14 ec8799_3238_1_305 ec8799_3238_1_199 (ec8799_3238_1_623 Bit ec_h1 p u n)

private theorem ec8799_3238_1_627 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_360) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_360 Bool.false (nat_lit 31) (ec8799_3238_1_624 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_628 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_327 ec8799_3238_1_341) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_570 Bit ec_h1 p u n (ec8799_3238_1_507 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_629 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_381 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_374 ec8799_3238_1_381) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_374 ec8799_3238_1_381 Bool.false Bool.false (ec8799_3238_1_628 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_630 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_335 ec8799_3238_1_331) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_532 Bit ec_h1 p u n (ec8799_3238_1_557 Bit ec_h1 p u n)

private theorem ec8799_3238_1_631 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_326 ec8799_3238_1_332) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_564 Bit ec_h1 p u n (ec8799_3238_1_531 Bit ec_h1 p u n)

private theorem ec8799_3238_1_632 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_375 ec8799_3238_1_372) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_375 ec8799_3238_1_372 Bool.false Bool.false (ec8799_3238_1_630 Bit ec_h1 p u n)

private theorem ec8799_3238_1_633 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_38 n) (ec8799_3238_1_167 p u))) (Nat.add ec8799_3238_1_213 ec8799_3238_1_218) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_553 Bit ec_h1 p u n (ec8799_3238_1_540 Bit ec_h1 p u n)

private theorem ec8799_3238_1_634 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LT.lt Real Real.instLT (ec8799_3238_1_180 p u n) (ec8799_3238_1_285 Bit ec_h1 p u n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_209 ec8799_3238_1_224) Bool.true :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_562 Bit ec_h1 p u n (ec8799_3238_1_537 Bit ec_h1 p u n)

private theorem ec8799_3238_1_635 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_373 ec8799_3238_1_368) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_373 ec8799_3238_1_368 Bool.false Bool.false (ec8799_3238_1_631 Bit ec_h1 p u n)

private theorem ec8799_3238_1_636 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3238_1_417 Bit ec_h1 p u n) (ec8799_3238_1_180 p u n) ec8799_3238_1_210 → @Eq Real (ec8799_3238_1_180 p u n) (ec8799_3238_1_48 n (ec8799_3238_1_167 p u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_295 ec8799_3238_1_210) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_427 Bit ec_h1 p u n (ec8799_3238_1_48 n (ec8799_3238_1_167 p u)) (ec8799_3238_1_180 p u n) ec8799_3238_1_295 ec8799_3238_1_210 (ec8799_3238_1_633 Bit ec_h1 p u n)

private theorem ec8799_3238_1_637 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_145 Bit ec_h1 p n) (ec8799_3238_1_48 n (ec8799_3238_1_107 Bit ec_h1 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_254 ec8799_3238_1_310) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_477 Bit ec_h1 p u n (ec8799_3238_1_606 Bit ec_h1 p u n)

private theorem ec8799_3238_1_638 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_221 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_192 p u) ec8799_3238_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_227 ec8799_3238_1_317) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_530 Bit ec_h1 p u n (ec8799_3238_1_590 Bit ec_h1 p u n)

private theorem ec8799_3238_1_639 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real ec8799_3238_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3238_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_211 ec8799_3238_1_202) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_576 Bit ec_h1 p u n (ec8799_3238_1_571 Bit ec_h1 p u n)

private theorem ec8799_3238_1_640 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_211 ec8799_3238_1_202) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_639 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec8799_3238_1_641 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3238_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3238_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_208 ec8799_3238_1_212) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_582 Bit ec_h1 p u n (ec8799_3238_1_568 Bit ec_h1 p u n)

private theorem ec8799_3238_1_642 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_208 ec8799_3238_1_212) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_641 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_3238_1_643 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 127871)) ec8799_3238_1_290) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_290 Bool.false (nat_lit 127871) (ec8799_3238_1_640 Bit ec_h1 p u n)

private theorem ec8799_3238_1_644 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 2996)) ec8799_3238_1_292) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_292 Bool.false (nat_lit 2996) (ec8799_3238_1_642 Bit ec_h1 p u n)

private theorem ec8799_3238_1_645 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real ec8799_3238_1_122 ec8799_3238_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_195 ec8799_3238_1_204) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_586 Bit ec_h1 p u n (ec8799_3238_1_567 Bit ec_h1 p u n)

private theorem ec8799_3238_1_646 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_195 ec8799_3238_1_204) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_645 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_3238_1_122 ec8799_3238_1_39 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec8799_3238_1_647 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_294 ec8799_3238_1_349) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_294 ec8799_3238_1_349 Bool.false Bool.false (ec8799_3238_1_644 Bit ec_h1 p u n)

private theorem ec8799_3238_1_648 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_291 ec8799_3238_1_370) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_291 ec8799_3238_1_370 Bool.false Bool.false (ec8799_3238_1_643 Bit ec_h1 p u n)

private theorem ec8799_3238_1_649 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 2547385)) ec8799_3238_1_287) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_287 Bool.false (nat_lit 2547385) (ec8799_3238_1_646 Bit ec_h1 p u n)

private theorem ec8799_3238_1_650 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_167 p u) (ec8799_3238_1_72 p (ec8799_3238_1_133 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_315 ec8799_3238_1_217) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_602 Bit ec_h1 p u n (ec8799_3238_1_539 Bit ec_h1 p u n)

private theorem ec8799_3238_1_651 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_315 ec8799_3238_1_217) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_650 Bit ec_h1 p u n ((ec8799_3238_1_151 p u).2.2.2.2.2.2.1 (ec8799_3238_1_433 p u hu))

private theorem ec8799_3238_1_652 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3238_1_354) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_354 Bool.false (nat_lit 31) (ec8799_3238_1_651 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_653 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_361 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_355 ec8799_3238_1_361) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_355 ec8799_3238_1_361 Bool.false Bool.false (ec8799_3238_1_652 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_654 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_285 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_165 Bit ec_h1 p n) (ec8799_3238_1_221 p u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_223 ec8799_3238_1_303) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_541 Bit ec_h1 p u n (ec8799_3238_1_625 Bit ec_h1 p u n)

private theorem ec8799_3238_1_655 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_294 ec8799_3238_1_349) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_647 Bit ec_h1 p u n (ec8799_3238_1_472 Bit ec_h1 p u n)

private theorem ec8799_3238_1_656 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real ec8799_3238_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3238_1_37 ec8799_3238_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_305 ec8799_3238_1_199) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_626 Bit ec_h1 p u n (ec8799_3238_1_581 Bit ec_h1 p u n)

private theorem ec8799_3238_1_657 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_305 ec8799_3238_1_199) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_656 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec8799_3238_1_658 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ (nat_lit 127871)) ec8799_3238_1_348) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n ec8799_3238_1_348 Bool.false (nat_lit 127871) (ec8799_3238_1_657 Bit ec_h1 p u n)

private theorem ec8799_3238_1_659 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @Eq Real (ec8799_3238_1_180 p u n) (ec8799_3238_1_48 n (ec8799_3238_1_167 p u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_295 ec8799_3238_1_210) Bool.false :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_636 Bit ec_h1 p u n (ec8799_3238_1_550 Bit ec_h1 p u n)

private theorem ec8799_3238_1_660 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_319 ec8799_3238_1_306) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_595 Bit ec_h1 p u n (ec8799_3238_1_621 Bit ec_h1 p u n)

private theorem ec8799_3238_1_661 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_308 ec8799_3238_1_313) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_622 Bit ec_h1 p u n (ec8799_3238_1_612 Bit ec_h1 p u n)

private theorem ec8799_3238_1_662 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_203 ec8799_3238_1_288) (Bool.or Bool.true Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_591 Bit ec_h1 p u n (ec8799_3238_1_649 Bit ec_h1 p u n)

private theorem ec8799_3238_1_663 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_355 ec8799_3238_1_361) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ ec8799_3238_1_653 Bit ec_h1 p u n hu (ec8799_3238_1_627 Bit ec_h1 p u n hu)

private theorem ec8799_3238_1_664 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_312 ec8799_3238_1_350) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_603 Bit ec_h1 p u n (ec8799_3238_1_658 Bit ec_h1 p u n)

private theorem ec8799_3238_1_665 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_316 ec8799_3238_1_369) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_607 Bit ec_h1 p u n (ec8799_3238_1_660 Bit ec_h1 p u n)

private theorem ec8799_3238_1_666 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_383 ec8799_3238_1_393) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_383 ec8799_3238_1_393 Bool.false Bool.false (ec8799_3238_1_665 Bit ec_h1 p u n)

private theorem ec8799_3238_1_667 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_291 ec8799_3238_1_370) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_648 Bit ec_h1 p u n (ec8799_3238_1_655 Bit ec_h1 p u n)

private theorem ec8799_3238_1_668 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) ec8799_3238_1_399 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_380 ec8799_3238_1_399) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n ec8799_3238_1_380 ec8799_3238_1_399 Bool.false Bool.false (ec8799_3238_1_667 Bit ec_h1 p u n)

private theorem ec8799_3238_1_669 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_373 ec8799_3238_1_368) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_635 Bit ec_h1 p u n (ec8799_3238_1_661 Bit ec_h1 p u n)

private theorem ec8799_3238_1_670 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_375 ec8799_3238_1_372) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_632 Bit ec_h1 p u n (ec8799_3238_1_664 Bit ec_h1 p u n)

private theorem ec8799_3238_1_671 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_383 ec8799_3238_1_393) (Bool.or Bool.false Bool.false) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_666 Bit ec_h1 p u n (ec8799_3238_1_670 Bit ec_h1 p u n)

private theorem ec8799_3238_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec8799_3238_1_215 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec8799_3238_1_189 p u))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_337 p u

private theorem ec8799_3238_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_273 p u

private theorem ec8799_3238_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) (y a b c : Real), @Eq Real (ec8799_3238_1_215 p u) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_215 p u) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_216 p u

private theorem ec8799_3238_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) ec8799_3238_1_6 (ec8799_3238_1_200 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_366 p u

private theorem ec8799_3238_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) ec8799_3238_1_6 (ec8799_3238_1_200 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_377 p u

private theorem ec8799_3238_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_299 p u

private theorem ec8799_3238_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_268 p u

private theorem ec8799_3238_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @Eq Real (ec8799_3238_1_215 p u) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_215 p u) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_219 p u

private theorem ec8799_3238_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_300 p u

private theorem ec8799_3238_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_293 p u) ec8799_3238_1_21 (ec8799_3238_1_293 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_298 p u

private theorem ec8799_3238_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_259 p u) ec8799_3238_1_21 (ec8799_3238_1_259 p u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3238_1_271 p u

private theorem ec8799_3238_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_162 p u) → @LE.le Real Real.instLE (ec8799_3238_1_162 p u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_162 p u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_162 p u)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_174 p u n

private theorem ec8799_3238_1_693 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (ec8799_3238_1_46 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_46 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_46 Bit ec_h1) → @LE.le Real Real.instLE (ec8799_3238_1_46 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_24 p) → @LE.le Real Real.instLE (ec8799_3238_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_46 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_24 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_46 Bit ec_h1) (ec8799_3238_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_46 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_24 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3238_1_104 Bit ec_h1 p

private theorem ec8799_3238_1_698 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (ec8799_3238_1_171 Bit ec_h1 p n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3238_1_344 Bit ec_h1 p n

private theorem ec8799_3238_1_701 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_101 Bit ec_h1 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3238_1_101 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_16 n) → @LE.le Real Real.instLE (ec8799_3238_1_16 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3238_1_101 Bit ec_h1 p) → @LE.le Real Real.instLE (ec8799_3238_1_101 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_101 Bit ec_h1 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_101 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_101 Bit ec_h1 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3238_1_140 Bit ec_h1 p n

private theorem ec8799_3238_1_702 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n (ec8799_3238_1_91 Bit ec_h1 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (@Nat.cast Real Real.instNatCast (ec8799_3238_1_91 Bit ec_h1 p))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3238_1_97 Bit ec_h1 p n

private theorem ec8799_3238_1_704 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (ec8799_3238_1_154 Bit ec_h1 p n) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_154 Bit ec_h1 p n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3238_1_160 Bit ec_h1 p n

private theorem ec8799_3238_1_710 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.add k l) (Bool.or s t) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_428 Bit ec_h1 p u n

private theorem ec8799_3238_1_712 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3238_1_21 d) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_338 Bit ec_h1 p u n

private theorem ec8799_3238_1_713 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_342 Bit ec_h1 p u n

private theorem ec8799_3238_1_714 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) ec8799_3238_1_6 (ec8799_3238_1_276 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_388 Bit ec_h1 p u n

private theorem ec8799_3238_1_720 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3238_1_417 Bit ec_h1 p u n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_425 Bit ec_h1 p u n

private theorem ec8799_3238_1_721 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3238_1_21 d) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) ↦ ec8799_3238_1_339 Bit ec_h1 p u n

private theorem ec8799_3238_1_722 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → @LT.lt Real Real.instLT (ec8799_3238_1_695 p u n) (ec8799_3238_1_719 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_3238_1_719 Bit ec_h1 p u n) (ec8799_3238_1_695 p u n) h

private theorem ec8799_3238_1_723 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_719 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_695 p u n) (ec8799_3238_1_719 Bit ec_h1 p u n) ((ec8799_3238_1_692 p u n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1 ((ec8799_3238_1_151 p u).1 (ec8799_3238_1_13 p) (ec8799_3238_1_31 u ec8799_3238_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1)) (ec8799_3238_1_722 Bit ec_h1 p u n h)

private theorem ec8799_3238_1_724 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_708 Bit ec_h1 p u n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_719 Bit ec_h1 p u n) (ec8799_3238_1_708 Bit ec_h1 p u n) (ec8799_3238_1_723 Bit ec_h1 p u n h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec8799_3238_1_719 Bit ec_h1 p u n) (ec8799_3238_1_708 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_3238_1_681 p u) (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_719 Bit ec_h1 p u n) (ec8799_3238_1_708 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_3238_1_228 p u (ec8799_3238_1_699 Bit ec_h1 p n)) (ec8799_3238_1_719 Bit ec_h1 p u n) (ec8799_3238_1_718 Bit ec_h1 p u n) (ec8799_3238_1_677 p u (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_688 p u) (ec8799_3238_1_707 Bit ec_h1 p n) (ec8799_3238_1_718 Bit ec_h1 p u n) (ec8799_3238_1_683 p u) (ec8799_3238_1_704 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_688 p u) ec8799_3238_1_39 (ec8799_3238_1_688 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec8799_3238_1_688 p u)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_681 p u) (ec8799_3238_1_707 Bit ec_h1 p n) (ec8799_3238_1_688 p u) (ec8799_3238_1_718 Bit ec_h1 p u n) (ec8799_3238_1_704 Bit ec_h1 p n) (ec8799_3238_1_683 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3238_1_699 Bit ec_h1 p n) ec8799_3238_1_39 (ec8799_3238_1_688 p u) (ec8799_3238_1_688 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_3238_1_688 p u))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3238_1_708 Bit ec_h1 p u n)) (ec8799_3238_1_702 Bit ec_h1 p n)))

private theorem ec8799_3238_1_725 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_705 Bit ec_h1 p n) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3238_1_705 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_705 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_708 Bit ec_h1 p u n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3238_1_681 p u) (ec8799_3238_1_705 Bit ec_h1 p n)).2.2.2.2.2.1 (ec8799_3238_1_51 (ec8799_3238_1_293 p u) (Nat.add ec8799_3238_1_92 ec8799_3238_1_113) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_681 p u) (nat_lit 0) ec8799_3238_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_3238_1_676 p u)) (ec8799_3238_1_684 p u ec8799_3238_1_6 (ec8799_3238_1_681 p u) (ec8799_3238_1_690 p u) (ec8799_3238_1_686 p u)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_3238_1_676 p u) ec8799_3238_1_92 ec8799_3238_1_113 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_3238_1_676 p u) ec8799_3238_1_78 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_3238_1_676 p u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_672 p u) (nat_lit 0) ec8799_3238_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_3238_1_676 p u)) (ec8799_3238_1_680 p u (nat_lit 1) (ec8799_3238_1_672 p u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_3238_1_679 p u)) (ec8799_3238_1_51 (ec8799_3238_1_259 p u) (Nat.add ec8799_3238_1_96 ec8799_3238_1_111) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_672 p u) (nat_lit 0) ec8799_3238_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_3238_1_689 p u)) (ec8799_3238_1_675 p u (nat_lit 1) (ec8799_3238_1_672 p u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_3238_1_678 p u)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_3238_1_689 p u) ec8799_3238_1_96 ec8799_3238_1_111 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_3238_1_689 p u) ec8799_3238_1_83 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_3238_1_689 p u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_673 p u) (nat_lit 0) ec8799_3238_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_3238_1_689 p u)) (ec8799_3238_1_682 p u ec8799_3238_1_6 (ec8799_3238_1_673 p u) (ec8799_3238_1_690 p u) (ec8799_3238_1_687 p u)) ((ec8799_3238_1_152 p u).1 (ec8799_3238_1_13 p) (ec8799_3238_1_31 u ec8799_3238_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_3238_1_689 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_3238_1_673 p u)) (ec8799_3238_1_672 p u) ec8799_3238_1_89 ec8799_3238_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_3238_1_689 p u) (ec8799_3238_1_673 p u) ec8799_3238_1_75 (nat_lit 2) (ec8799_3238_1_675 p u ec8799_3238_1_6 (ec8799_3238_1_673 p u) (ec8799_3238_1_690 p u) (ec8799_3238_1_687 p u))) (ec8799_3238_1_682 p u (nat_lit 1) (ec8799_3238_1_672 p u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_3238_1_678 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec8799_3238_1_672 p u) (ec8799_3238_1_673 p u) Bool.false (nat_lit 2) (nat_lit 0) (ec8799_3238_1_187 p u))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_3238_1_676 p u) (ec8799_3238_1_685 p u) (ec8799_3238_1_681 p u) ec8799_3238_1_79 ec8799_3238_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_3238_1_676 p u) (ec8799_3238_1_672 p u) ec8799_3238_1_49 (nat_lit 2) (ec8799_3238_1_684 p u (nat_lit 1) (ec8799_3238_1_672 p u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_3238_1_679 p u))) (ec8799_3238_1_680 p u ec8799_3238_1_6 (ec8799_3238_1_681 p u) (ec8799_3238_1_690 p u) (ec8799_3238_1_686 p u)) (ec8799_3238_1_674 p u))))) (ec8799_3238_1_724 Bit ec_h1 p u n h))

private theorem ec8799_3238_1_726 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3238_1_16 n) (ec8799_3238_1_162 p u)) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ (ec8799_3238_1_172 p u n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3238_1_16 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_16 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_705 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_16 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_696 Bit ec_h1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_705 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_701 Bit ec_h1 p n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec8799_3238_1_91 Bit ec_h1 p)).1) (ec8799_3238_1_725 Bit ec_h1 p u n h))) (ec8799_3238_1_433 p u hu)

private theorem ec8799_3238_1_727 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_694 Bit ec_h1 p) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3238_1_694 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_694 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_703 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec8799_3238_1_36 n (ec8799_3238_1_694 Bit ec_h1 p)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_703 Bit ec_h1 p n) (ec8799_3238_1_725 Bit ec_h1 p u n h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_703 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_3238_1_16 n) (ec8799_3238_1_696 Bit ec_h1 p) (ec8799_3238_1_694 Bit ec_h1 p) (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_703 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3238_1_705 Bit ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3238_1_703 Bit ec_h1 p n)) (ec8799_3238_1_40 Bit ec_h1 p)))))

private theorem ec8799_3238_1_728_q846_oai :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → @LE.le Nat instLENat (@Fintype.card Bit ec_h1) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n)) → False :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) (hBit : @LE.le Nat instLENat (@Fintype.card Bit ec_h1) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec8799_3238_1_284 Bit ec_h1 p u n) (ec8799_3238_1_178 p u n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 29080400) ec8799_3238_1_188 (ec8799_3238_1_416 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_435 ec8799_3238_1_436) (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_435 ec8799_3238_1_436 Bool.true Bool.true (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_408 ec8799_3238_1_411 Bool.true Bool.false (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_376 ec8799_3238_1_391 Bool.true Bool.false (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_351 ec8799_3238_1_323 Bool.false Bool.true (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_347 Bool.false (nat_lit 31) (ec8799_3238_1_460 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3238_1_691 Bit ec_h1) (ec8799_3238_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_3238_1_2 Bit ec_h1) (ec8799_3238_1_116 p) hBit) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3238_1_691 Bit ec_h1) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_691 Bit ec_h1) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_694 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_691 Bit ec_h1) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_24 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_694 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_693 Bit ec_h1 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)).1) (ec8799_3238_1_727 Bit ec_h1 p u n h)))))) (ec8799_3238_1_662 Bit ec_h1 p u n)) (ec8799_3238_1_669 Bit ec_h1 p u n)) (ec8799_3238_1_671 Bit ec_h1 p u n)) (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_414 ec8799_3238_1_432 Bool.false Bool.true (ec8799_3238_1_668 Bit ec_h1 p u n (ec8799_3238_1_629 Bit ec_h1 p u n hu (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_353 ec8799_3238_1_357 Bool.false Bool.false (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_352 Bool.false (nat_lit 31) (ec8799_3238_1_654 Bit ec_h1 p u n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_681 p u)).2.2.2.2.2.2.2.2.2.2.1 (ec8799_3238_1_723 Bit ec_h1 p u n h)))) (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_356 Bool.false (nat_lit 31) (ec8799_3238_1_638 Bit ec_h1 p u n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec8799_3238_1_681 p u) (ec8799_3238_1_672 p u) Bool.false (nat_lit 2) (nat_lit 1) (ec8799_3238_1_222 p u) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3238_1_672 p u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3238_1_672 p u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3238_1_717 Bit ec_h1 p u n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_672 p u)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_705 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec8799_3238_1_121 Bit ec_h1 p n)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec8799_3238_1_699 Bit ec_h1 p n) (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_702 Bit ec_h1 p n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec8799_3238_1_21 (ec8799_3238_1_334 Bit ec_h1 p u n) (Nat.add ec8799_3238_1_78 ec8799_3238_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_717 Bit ec_h1 p u n) (nat_lit 0) ec8799_3238_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_3238_1_709 Bit ec_h1 p u n)) (ec8799_3238_1_721 Bit ec_h1 p u n ec8799_3238_1_6 (ec8799_3238_1_717 Bit ec_h1 p u n) (ec8799_3238_1_715 Bit ec_h1 p u n) (ec8799_3238_1_713 Bit ec_h1 p u n)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_3238_1_709 Bit ec_h1 p u n) ec8799_3238_1_78 ec8799_3238_1_112 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_3238_1_709 Bit ec_h1 p u n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3238_1_708 Bit ec_h1 p u n) (nat_lit 0) ec8799_3238_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_3238_1_709 Bit ec_h1 p u n)) (ec8799_3238_1_712 Bit ec_h1 p u n (nat_lit 1) (ec8799_3238_1_708 Bit ec_h1 p u n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_3238_1_714 Bit ec_h1 p u n)) (ec8799_3238_1_724 Bit ec_h1 p u n h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_3238_1_709 Bit ec_h1 p u n) (ec8799_3238_1_708 Bit ec_h1 p u n) (ec8799_3238_1_711 Bit ec_h1 p u n) ec8799_3238_1_49 ec8799_3238_1_87 (ec8799_3238_1_721 Bit ec_h1 p u n (nat_lit 1) (ec8799_3238_1_708 Bit ec_h1 p u n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_3238_1_714 Bit ec_h1 p u n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_3238_1_709 Bit ec_h1 p u n) (ec8799_3238_1_717 Bit ec_h1 p u n) ec8799_3238_1_74 (nat_lit 2) (ec8799_3238_1_712 Bit ec_h1 p u n ec8799_3238_1_6 (ec8799_3238_1_717 Bit ec_h1 p u n) (ec8799_3238_1_715 Bit ec_h1 p u n) (ec8799_3238_1_713 Bit ec_h1 p u n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_681 p u) (ec8799_3238_1_685 p u) (ec8799_3238_1_708 Bit ec_h1 p u n) (ec8799_3238_1_711 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_3238_1_161 Bit ec_h1 p n (ec8799_3238_1_681 p u)) (ec8799_3238_1_708 Bit ec_h1 p u n) (ec8799_3238_1_716 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_681 p u) (ec8799_3238_1_706 Bit ec_h1 p n) (ec8799_3238_1_688 p u) (ec8799_3238_1_716 Bit ec_h1 p u n) (ec8799_3238_1_698 Bit ec_h1 p n) (ec8799_3238_1_683 p u) (ec8799_3238_1_28 n (ec8799_3238_1_697 Bit ec_h1 p) (ec8799_3238_1_688 p u) (ec8799_3238_1_700 Bit ec_h1 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec8799_3238_1_681 p u) (ec8799_3238_1_697 Bit ec_h1 p) ec8799_3238_1_39 (ec8799_3238_1_697 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec8799_3238_1_697 Bit ec_h1 p))))) (ec8799_3238_1_677 p u (ec8799_3238_1_705 Bit ec_h1 p n) (ec8799_3238_1_688 p u) (ec8799_3238_1_706 Bit ec_h1 p n) (ec8799_3238_1_716 Bit ec_h1 p u n) (ec8799_3238_1_683 p u) (ec8799_3238_1_698 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec8799_3238_1_16 n) (ec8799_3238_1_688 p u) (ec8799_3238_1_697 Bit ec_h1 p) (ec8799_3238_1_700 Bit ec_h1 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3238_1_681 p u) ec8799_3238_1_39 (ec8799_3238_1_697 Bit ec_h1 p) (ec8799_3238_1_697 Bit ec_h1 p) (ec8799_3238_1_149 Bit ec_h1 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec8799_3238_1_705 Bit ec_h1 p n) (nat_lit 2) (ec8799_3238_1_672 p u) (ec8799_3238_1_717 Bit ec_h1 p u n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3238_1_717 Bit ec_h1 p u n))) (ec8799_3238_1_674 p u))))))))))))) (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_394 ec8799_3238_1_401 Bool.false Bool.true (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_359 ec8799_3238_1_385 Bool.false Bool.false (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_358 Bool.false (nat_lit 31) (ec8799_3238_1_637 Bit ec_h1 p u n ((ec8799_3238_1_701 Bit ec_h1 p n).2.2.2.2.1 (ec8799_3238_1_725 Bit ec_h1 p u n h)))) (ec8799_3238_1_663 Bit ec_h1 p u n hu)) (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_378 ec8799_3238_1_382 Bool.true Bool.false (ec8799_3238_1_616 Bit ec_h1 p u n hu (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_296 Bool.true (nat_lit 31) (ec8799_3238_1_634 Bit ec_h1 p u n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec8799_3238_1_695 p u n) (ec8799_3238_1_719 Bit ec_h1 p u n) (ec8799_3238_1_722 Bit ec_h1 p u n h) (ec8799_3238_1_726 Bit ec_h1 p u n hu h))))) (ec8799_3238_1_710 Bit ec_h1 p u n ec8799_3238_1_345 ec8799_3238_1_365 Bool.false Bool.false (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_343 Bool.false (nat_lit 31) (ec8799_3238_1_659 Bit ec_h1 p u n ((ec8799_3238_1_692 p u n).2.2.2.2.2.2.1 (ec8799_3238_1_726 Bit ec_h1 p u n hu h)))) (ec8799_3238_1_720 Bit ec_h1 p u n ec8799_3238_1_364 Bool.false (nat_lit 31) (ec8799_3238_1_604 Bit ec_h1 p u n ((ec8799_3238_1_693 Bit ec_h1 p).2.2.2.2.1 (ec8799_3238_1_727 Bit ec_h1 p u n h))))))))) ((by decide +kernel))

/-! ### Pad tensor -/

/-! ### Width-cost estimates -/

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_728_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_728_q846_oai
