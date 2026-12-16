-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.strip_cost_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:59.565536+00:00
-- url     : https://prove2.me/submissions/dfb4ad26-245d-46aa-bb73-634888d817a0

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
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
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_a9.hex_e4.Def_OAIQ846ER033
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

/-! ## Cancellation and gain -/

/-! ## Combining -/

/-! ## Price secant -/

private theorem ec73359_12445_1_5 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec73359_12445_1_37 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_6 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_6 q p))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_12445_1_6 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_6 q p))) (@LE.le Real Real.instLE (ec73359_12445_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_12445_1_6 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12445_1_6 q p)

private theorem ec73359_12445_1_39 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LE.le Real Real.instLE (ec73359_12445_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec73359_12445_1_6 q p)

private theorem ec73359_12445_1_40 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec73359_12445_1_56 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_6 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_37 q p).1

private theorem ec73359_12445_1_77 :
    ∀ (q : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) b → @Eq Real x y → @Eq Real a b :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec73359_12445_1_59 q)

private theorem ec73359_12445_1_80 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_33), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 s ec73359_12445_1_33 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68) ec73359_12445_1_33

private theorem ec73359_12445_1_84 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_33) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 68) ec73359_12445_1_33 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 68) ec73359_12445_1_33

private theorem ec73359_12445_1_87 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_33) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68) ec73359_12445_1_33

private theorem ec73359_12445_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_33) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68) ec73359_12445_1_33

private theorem ec73359_12445_1_102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_33) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68) ec73359_12445_1_33

private theorem ec73359_12445_1_104 :
    ∀ (q : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 16)) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 16)) y) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec73359_12445_1_59 q) (nat_lit 16)

private theorem ec73359_12445_1_107 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec73359_12445_1_108 :
    ∀ (q : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LE.le Real Real.instLE (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_59 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_59 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_12445_1_59 q)

private theorem ec73359_12445_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_89), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 s ec73359_12445_1_89 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73359_12445_1_89

private theorem ec73359_12445_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73359_12445_1_89

private theorem ec73359_12445_1_138 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73359_12445_1_89

private theorem ec73359_12445_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73359_12445_1_89

private theorem ec73359_12445_1_140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec73359_12445_1_47) (@Nat.cast Real Real.instNatCast q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec73359_12445_1_47 q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p)

private theorem ec73359_12445_1_159 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec73359_12445_1_164 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec73359_12445_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_43)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_43)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LE.le Real Real.instLE (ec73359_12445_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_43) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_39 q p ec73359_12445_1_43 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_12445_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_46)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LE.le Real Real.instLE (ec73359_12445_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_46) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_39 q p ec73359_12445_1_46 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_12445_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_6 q p) → @LE.le Real Real.instLE (ec73359_12445_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_39 q p ec73359_12445_1_45 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_12445_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_174 q p).2.1

private theorem ec73359_12445_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_6 q p) ec73359_12445_1_43)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_173 q p).2.1

private theorem ec73359_12445_1_206 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec73359_12445_1_204 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec73359_12445_1_204 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_12445_1_204

private theorem ec73359_12445_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_209 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_209 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_209 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_209 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p))) (@LE.le Real Real.instLE (ec73359_12445_1_209 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12445_1_209 q p)

private theorem ec73359_12445_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_205 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_205 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_205 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_205 q p))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_205 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_12445_1_205 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_205 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_205 q p))) (@LE.le Real Real.instLE (ec73359_12445_1_205 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_12445_1_205 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12445_1_205 q p)

private theorem ec73359_12445_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_207 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_207 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_207 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_207 q p))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_207 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_12445_1_207 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_207 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_207 q p))) (@LE.le Real Real.instLE (ec73359_12445_1_207 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_12445_1_207 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12445_1_207 q p)

private theorem ec73359_12445_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_209 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_219 q p).1

private theorem ec73359_12445_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12445_1_205 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_205 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_222 q p).1

private theorem ec73359_12445_1_269 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec73359_12445_1_195 (ec73359_12445_1_28 q)) (ec73359_12445_1_28 q) Bool.false (nat_lit 100) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_12445_1_195 (ec73359_12445_1_28 q) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec73359_12445_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec73359_12445_1_193 ec73359_12445_1_34) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec73359_12445_1_34) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec73359_12445_1_34) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73359_12445_1_193 ec73359_12445_1_34 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec73359_12445_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_241 q p) ec73359_12445_1_47)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_241 q p) ec73359_12445_1_47)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_241 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LE.le Real Real.instLE (ec73359_12445_1_241 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_241 q p) ec73359_12445_1_47) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec73359_12445_1_241 q p) ec73359_12445_1_47 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_12445_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_241 q p) ec73359_12445_1_47)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12445_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_241 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_288 q p).2.1

private theorem ec73359_12445_1_326 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298

private theorem ec73359_12445_1_328 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298

private theorem ec73359_12445_1_329 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298 ec73359_12445_1_44 ec73359_12445_1_298 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298

private theorem ec73359_12445_1_340 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305

private theorem ec73359_12445_1_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305

private theorem ec73359_12445_1_344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305 ec73359_12445_1_38 ec73359_12445_1_305 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305

private theorem ec73359_12445_1_366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec73359_12445_1_204 (ec73359_12445_1_237 q p)) (ec73359_12445_1_237 q p) Bool.false (nat_lit 16) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_206 (ec73359_12445_1_237 q p) Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))

private theorem ec73359_12445_1_367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_320 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LT.lt Real Real.instLT (ec73359_12445_1_320 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_320 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec73359_12445_1_320 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_320 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LE.le Real Real.instLE (ec73359_12445_1_320 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_320 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec73359_12445_1_320 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_59 q) → @LE.le Real Real.instLE (ec73359_12445_1_59 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_320 q p) → @LE.le Real Real.instLE (ec73359_12445_1_320 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_59 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_320 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_59 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_320 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_108 q (ec73359_12445_1_320 q p)

private theorem ec73359_12445_1_368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_239 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LT.lt Real Real.instLT (ec73359_12445_1_239 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_241 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_239 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_241 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec73359_12445_1_239 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_239 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LE.le Real Real.instLE (ec73359_12445_1_239 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_241 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_239 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_241 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec73359_12445_1_239 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_241 q p) → @LE.le Real Real.instLE (ec73359_12445_1_241 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_239 q p) → @LE.le Real Real.instLE (ec73359_12445_1_239 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_241 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_239 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_241 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_239 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)

private theorem ec73359_12445_1_388 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_53 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q)

private theorem ec73359_12445_1_392 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_53 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q)

private theorem ec73359_12445_1_396 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q) ec73359_12445_1_53 (ec73359_12445_1_341 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q)

private theorem ec73359_12445_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406

private theorem ec73359_12445_1_450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec73359_12445_1_21 (ec73359_12445_1_421 q p) ec73359_12445_1_21 (ec73359_12445_1_421 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec73359_12445_1_21 (ec73359_12445_1_421 q p)

private theorem ec73359_12445_1_451 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406 ec73359_12445_1_54 ec73359_12445_1_406 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406

private theorem ec73359_12445_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406

private theorem ec73359_12445_1_462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_459 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_459 q p)

private theorem ec73359_12445_1_463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_411 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_70 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_411 q p) → @LT.lt Real Real.instLT (ec73359_12445_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_411 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_70 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12445_1_411 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec73359_12445_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_411 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_70 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_411 q p) → @LE.le Real Real.instLE (ec73359_12445_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_411 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_70 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12445_1_411 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec73359_12445_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_411 q p) → @LE.le Real Real.instLE (ec73359_12445_1_411 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12445_1_70 q p) → @LE.le Real Real.instLE (ec73359_12445_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_411 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_70 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_411 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_70 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)

private theorem ec73359_12445_1_471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_469 q p) (ec73359_12445_1_469 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73359_12445_1_469 q p)

private theorem ec73359_12445_1_487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec73359_12445_1_204 (ec73359_12445_1_320 q p)) (ec73359_12445_1_320 q p) Bool.false (nat_lit 16) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_206 (ec73359_12445_1_320 q p) Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))

private theorem ec73359_12445_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (b : Real), (@LE.le Real Real.instLE (ec73359_12445_1_491 q p) b → False) → @LT.lt Real Real.instLT b (ec73359_12445_1_491 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73359_12445_1_491 q p)

private theorem ec73359_12445_1_518 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12445_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec73359_12445_1_301 Bool.false (nat_lit 10000) (nat_lit 1) ec73359_12445_1_270

private theorem ec73359_12445_1_547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_544 q p) (ec73359_12445_1_544 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73359_12445_1_544 q p)

private theorem ec73359_12445_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_553 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_553 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_102 (ec73359_12445_1_553 q p)

private theorem ec73359_12445_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_553 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_553 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_101 (ec73359_12445_1_553 q p)

private theorem ec73359_12445_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_553 q p) ec73359_12445_1_33 (ec73359_12445_1_553 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_80 (ec73359_12445_1_553 q p)

private theorem ec73359_12445_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_599 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_599 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_102 (ec73359_12445_1_599 q p)

private theorem ec73359_12445_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec73359_12445_1_365 q p) (ec73359_12445_1_488 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_365 q p) (ec73359_12445_1_488 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec73359_12445_1_365 q p) (ec73359_12445_1_488 q p)

private theorem ec73359_12445_1_622 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_599 q p) ec73359_12445_1_33 (ec73359_12445_1_599 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_80 (ec73359_12445_1_599 q p)

private theorem ec73359_12445_1_624 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_599 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_599 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_101 (ec73359_12445_1_599 q p)

private theorem ec73359_12445_1_633 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298 ec73359_12445_1_16 ec73359_12445_1_146 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298 ec73359_12445_1_16 ec73359_12445_1_194 ec73359_12445_1_146 ec73359_12445_1_329

private theorem ec73359_12445_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p) ec73359_12445_1_33 (ec73359_12445_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_80 (ec73359_12445_1_630 q p)

private theorem ec73359_12445_1_642 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305 ec73359_12445_1_3 ec73359_12445_1_149 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305 ec73359_12445_1_3 ec73359_12445_1_216 ec73359_12445_1_149 ec73359_12445_1_344

private theorem ec73359_12445_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_101 (ec73359_12445_1_630 q p)

private theorem ec73359_12445_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_33 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_102 (ec73359_12445_1_630 q p)

private theorem ec73359_12445_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec73359_12445_1_373 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) (ec73359_12445_1_237 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12445_1_373 q p) (ec73359_12445_1_237 q p) Bool.false (nat_lit 16) (nat_lit 0) (ec73359_12445_1_366 q p)

private theorem ec73359_12445_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_649 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12445_1_649 q p)

private theorem ec73359_12445_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_649 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_649 q p)

private theorem ec73359_12445_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_649 q p) ec73359_12445_1_154 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_649 q p) (Nat.mul (Nat.succ n) ec73359_12445_1_154) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_649 q p) ec73359_12445_1_154

private theorem ec73359_12445_1_688 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q) ec73359_12445_1_7 (ec73359_12445_1_115 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q) ec73359_12445_1_7 (ec73359_12445_1_272 q) (ec73359_12445_1_115 q) (ec73359_12445_1_396 q)

private theorem ec73359_12445_1_709 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_649 q p) ec73359_12445_1_176 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_649 q p) ec73359_12445_1_198 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_649 q p) (Nat.add ec73359_12445_1_176 ec73359_12445_1_198) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_649 q p) ec73359_12445_1_176 ec73359_12445_1_198

private theorem ec73359_12445_1_716 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406 ec73359_12445_1_12 ec73359_12445_1_145 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406 ec73359_12445_1_12 ec73359_12445_1_301 ec73359_12445_1_145 ec73359_12445_1_451

private theorem ec73359_12445_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec73359_12445_1_488 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) (ec73359_12445_1_320 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12445_1_488 q p) (ec73359_12445_1_320 q p) Bool.false (nat_lit 16) (nat_lit 0) (ec73359_12445_1_487 q p)

private theorem ec73359_12445_1_770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_553 q p) ec73359_12445_1_0 (ec73359_12445_1_422 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_87 (ec73359_12445_1_553 q p) ec73359_12445_1_0 (ec73359_12445_1_237 q p) (ec73359_12445_1_422 q p) (ec73359_12445_1_568 q p)

private theorem ec73359_12445_1_773 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) ec73359_12445_1_89 (ec73359_12445_1_769 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_112 (ec73359_12445_1_769 q p)

private theorem ec73359_12445_1_775 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_126 (ec73359_12445_1_769 q p)

private theorem ec73359_12445_1_776 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_139 (ec73359_12445_1_769 q p)

private theorem ec73359_12445_1_777 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_138 (ec73359_12445_1_769 q p)

private theorem ec73359_12445_1_783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) ec73359_12445_1_89 (ec73359_12445_1_781 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_112 (ec73359_12445_1_781 q p)

private theorem ec73359_12445_1_784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_139 (ec73359_12445_1_781 q p)

private theorem ec73359_12445_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_126 (ec73359_12445_1_781 q p)

private theorem ec73359_12445_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_138 (ec73359_12445_1_781 q p)

private theorem ec73359_12445_1_788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_786 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_786 q p)

private theorem ec73359_12445_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_786 q p)

private theorem ec73359_12445_1_796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_599 q p) ec73359_12445_1_0 (ec73359_12445_1_500 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_87 (ec73359_12445_1_599 q p) ec73359_12445_1_0 (ec73359_12445_1_299 q p) (ec73359_12445_1_500 q p) (ec73359_12445_1_622 q p)

private theorem ec73359_12445_1_800 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p) ec73359_12445_1_0 (ec73359_12445_1_524 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_87 (ec73359_12445_1_630 q p) ec73359_12445_1_0 (ec73359_12445_1_320 q p) (ec73359_12445_1_524 q p) (ec73359_12445_1_641 q p)

private theorem ec73359_12445_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p)) (ec73359_12445_1_320 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_33 ec73359_12445_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_644 q p ec73359_12445_1_0 (ec73359_12445_1_320 q p) (ec73359_12445_1_524 q p) (ec73359_12445_1_641 q p)

private theorem ec73359_12445_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_488 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_33 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_646 q p (nat_lit 1) (ec73359_12445_1_488 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec73359_12445_1_800 q p)

private theorem ec73359_12445_1_841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_297 (ec73359_12445_1_838 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)

private theorem ec73359_12445_1_843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)

private theorem ec73359_12445_1_844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)

private theorem ec73359_12445_1_845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)

private theorem ec73359_12445_1_846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_842 q p)

private theorem ec73359_12445_1_859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_41 q p) ec73359_12445_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec73359_12445_1_41 q p)) (Nat.mul n ec73359_12445_1_364) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_847 q p (ec73359_12445_1_41 q p) ec73359_12445_1_364

private theorem ec73359_12445_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_187 (ec73359_12445_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)

private theorem ec73359_12445_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)

private theorem ec73359_12445_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)

private theorem ec73359_12445_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)

private theorem ec73359_12445_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_867 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) ec73359_12445_1_44 (ec73359_12445_1_655 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_775 q p ec73359_12445_1_44 (ec73359_12445_1_638 q p) (ec73359_12445_1_655 q p) (ec73359_12445_1_773 q p)

private theorem ec73359_12445_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12445_1_860 q p)

private theorem ec73359_12445_1_875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_216 ec73359_12445_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12445_1_216) (Nat.mul n ec73359_12445_1_338) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_847 q p ec73359_12445_1_216 ec73359_12445_1_338

private theorem ec73359_12445_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) ec73359_12445_1_44 (ec73359_12445_1_737 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_785 q p ec73359_12445_1_44 (ec73359_12445_1_544 q p) (ec73359_12445_1_737 q p) (ec73359_12445_1_783 q p)

private theorem ec73359_12445_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_296 q p)) (ec73359_12445_1_600 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12445_1_411 q p) (ec73359_12445_1_296 q p) (ec73359_12445_1_492 q p) (ec73359_12445_1_327 q p ec73359_12445_1_58) (ec73359_12445_1_600 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p) (ec73359_12445_1_271 q p ec73359_12445_1_58) (ec73359_12445_1_300 q p) (ec73359_12445_1_492 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12445_1_241 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12445_1_239 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec73359_12445_1_241 q p) ec73359_12445_1_58 (ec73359_12445_1_300 q p) (ec73359_12445_1_300 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec73359_12445_1_300 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12445_1_296 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec73359_12445_1_296 q p) (ec73359_12445_1_492 q p) ec73359_12445_1_58 (ec73359_12445_1_492 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec73359_12445_1_492 q p)))

private theorem ec73359_12445_1_885 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_638 q p)) (ec73359_12445_1_694 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12445_1_59 q) (ec73359_12445_1_638 q p) (ec73359_12445_1_167 q ec73359_12445_1_58) (ec73359_12445_1_675 q p) (ec73359_12445_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12445_1_59 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12445_1_638 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec73359_12445_1_59 q) ec73359_12445_1_58 (ec73359_12445_1_675 q p) (ec73359_12445_1_675 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec73359_12445_1_675 q p)))

private theorem ec73359_12445_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)

private theorem ec73359_12445_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)

private theorem ec73359_12445_1_892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)

private theorem ec73359_12445_1_893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_354 (ec73359_12445_1_887 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)

private theorem ec73359_12445_1_895 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_905 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_894 q p)

private theorem ec73359_12445_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_27) ec73359_12445_1_480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12445_1_27)) (Nat.mul n ec73359_12445_1_480) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_905 q p ec73359_12445_1_27 ec73359_12445_1_480

private theorem ec73359_12445_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_25) ec73359_12445_1_498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12445_1_25)) (Nat.mul n ec73359_12445_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_905 q p ec73359_12445_1_25 ec73359_12445_1_498

private theorem ec73359_12445_1_908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_216 ec73359_12445_1_394 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12445_1_216) (Nat.mul n ec73359_12445_1_394) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_895 q p ec73359_12445_1_216 ec73359_12445_1_394

private theorem ec73359_12445_1_910 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_194 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298 (Nat.add ec73359_12445_1_162 ec73359_12445_1_196) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_194 (nat_lit 0) (ec73359_12445_1_61 ec73359_12445_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_12445_1_332) (ec73359_12445_1_326 ec73359_12445_1_16 ec73359_12445_1_194 ec73359_12445_1_146 ec73359_12445_1_329) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_12445_1_332 ec73359_12445_1_162 ec73359_12445_1_196 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_12445_1_332 ec73359_12445_1_113 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_12445_1_332 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 (nat_lit 0) ec73359_12445_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_12445_1_332) (ec73359_12445_1_328 (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec73359_12445_1_633) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_12445_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_58) ec73359_12445_1_194 ec73359_12445_1_117 ec73359_12445_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_12445_1_332 ec73359_12445_1_58 ec73359_12445_1_95 (nat_lit 2) (ec73359_12445_1_326 (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec73359_12445_1_633)) (ec73359_12445_1_328 ec73359_12445_1_16 ec73359_12445_1_194 ec73359_12445_1_146 ec73359_12445_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_12445_1_194 ec73359_12445_1_58 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec73359_12445_1_911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)

private theorem ec73359_12445_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)

private theorem ec73359_12445_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) ec73359_12445_1_16 (ec73359_12445_1_419 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_775 q p ec73359_12445_1_16 (ec73359_12445_1_488 q p) (ec73359_12445_1_419 q p) (ec73359_12445_1_871 q p)

private theorem ec73359_12445_1_915 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_321 (ec73359_12445_1_909 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)

private theorem ec73359_12445_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)

private theorem ec73359_12445_1_917 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_919 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_922 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_912 q p)

private theorem ec73359_12445_1_927 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_28 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_194 (ec73359_12445_1_28 q) ec73359_12445_1_910 (ec73359_12445_1_140 q p)

private theorem ec73359_12445_1_929 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_216 ec73359_12445_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12445_1_216) (Nat.mul n ec73359_12445_1_361) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_925 q p ec73359_12445_1_216 ec73359_12445_1_361

private theorem ec73359_12445_1_932 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) ec73359_12445_1_16 (ec73359_12445_1_682 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_785 q p ec73359_12445_1_16 (ec73359_12445_1_469 q p) (ec73359_12445_1_682 q p) (ec73359_12445_1_882 q p)

private theorem ec73359_12445_1_933 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_649 q p) (Nat.add ec73359_12445_1_152 ec73359_12445_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_649 q p) (ec73359_12445_1_330 q p) (ec73359_12445_1_488 q p) ec73359_12445_1_152 ec73359_12445_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_649 q p) (ec73359_12445_1_320 q p) ec73359_12445_1_120 (nat_lit 16) (ec73359_12445_1_646 q p ec73359_12445_1_0 (ec73359_12445_1_320 q p) (ec73359_12445_1_524 q p) (ec73359_12445_1_641 q p))) (ec73359_12445_1_644 q p (nat_lit 1) (ec73359_12445_1_488 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec73359_12445_1_800 q p)) (ec73359_12445_1_718 q p)

private theorem ec73359_12445_1_934 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_301 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406 (Nat.add ec73359_12445_1_161 ec73359_12445_1_197) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_301 (nat_lit 0) (ec73359_12445_1_65 ec73359_12445_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_12445_1_458) (ec73359_12445_1_457 ec73359_12445_1_12 ec73359_12445_1_301 ec73359_12445_1_145 ec73359_12445_1_451) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_12445_1_458 ec73359_12445_1_161 ec73359_12445_1_197 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_12445_1_458 ec73359_12445_1_134 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_12445_1_458 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 (nat_lit 0) ec73359_12445_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_12445_1_458) (ec73359_12445_1_446 (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_12445_1_716) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_12445_1_458 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec73359_12445_1_58) ec73359_12445_1_301 ec73359_12445_1_133 ec73359_12445_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_12445_1_458 ec73359_12445_1_58 ec73359_12445_1_98 (nat_lit 10000) (ec73359_12445_1_457 (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_12445_1_716)) (ec73359_12445_1_446 ec73359_12445_1_12 ec73359_12445_1_301 ec73359_12445_1_145 ec73359_12445_1_451) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_12445_1_301 ec73359_12445_1_58 Bool.false (nat_lit 10000) (nat_lit 0) ec73359_12445_1_270)))

private theorem ec73359_12445_1_935 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_6 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_301 (ec73359_12445_1_6 q p) ec73359_12445_1_934 (ec73359_12445_1_5 q p)

private theorem ec73359_12445_1_936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12445_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73359_12445_1_301 (ec73359_12445_1_6 q p) (ec73359_12445_1_5 q p) ec73359_12445_1_934

private theorem ec73359_12445_1_937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_207 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_224 q p).2.1 ((ec73359_12445_1_175 q p).1 (ec73359_12445_1_935 q p))

private theorem ec73359_12445_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12445_1_209 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_219 q p).2.1 ((ec73359_12445_1_174 q p).1 (ec73359_12445_1_935 q p))

private theorem ec73359_12445_1_939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12445_1_241 q p) ec73359_12445_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_288 q p).1 (ec73359_12445_1_938 q p)

private theorem ec73359_12445_1_942 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_286 (ec73359_12445_1_835 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_286 (ec73359_12445_1_251 q p) (ec73359_12445_1_835 q p) (ec73359_12445_1_841 q p)

private theorem ec73359_12445_1_943 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_179 (ec73359_12445_1_830 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_179 (ec73359_12445_1_713 q p) (ec73359_12445_1_830 q p) (ec73359_12445_1_861 q p)

private theorem ec73359_12445_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_59 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_216 (ec73359_12445_1_59 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305 (Nat.add ec73359_12445_1_158 ec73359_12445_1_211) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_216 (nat_lit 0) (ec73359_12445_1_64 ec73359_12445_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_12445_1_342) (ec73359_12445_1_340 ec73359_12445_1_3 ec73359_12445_1_216 ec73359_12445_1_149 ec73359_12445_1_344) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_12445_1_342 ec73359_12445_1_158 ec73359_12445_1_211 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_12445_1_342 ec73359_12445_1_127 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_12445_1_342 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 (nat_lit 0) ec73359_12445_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_12445_1_342) (ec73359_12445_1_343 (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec73359_12445_1_642) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_12445_1_342 ec73359_12445_1_110 ec73359_12445_1_240 ec73359_12445_1_137 ec73359_12445_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_12445_1_342 ec73359_12445_1_58 ec73359_12445_1_99 (nat_lit 69) (ec73359_12445_1_340 (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec73359_12445_1_642)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_12445_1_342 ec73359_12445_1_216 ec73359_12445_1_130 (nat_lit 100) (ec73359_12445_1_343 ec73359_12445_1_3 ec73359_12445_1_216 ec73359_12445_1_149 ec73359_12445_1_344)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73359_12445_1_194 (ec73359_12445_1_28 q) (ec73359_12445_1_140 q p) ec73359_12445_1_910)

private theorem ec73359_12445_1_945 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_59 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_59 q) (ec73359_12445_1_944 q p)

private theorem ec73359_12445_1_946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_335 (ec73359_12445_1_883 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_335 (ec73359_12445_1_281 q) (ec73359_12445_1_883 q p) (ec73359_12445_1_893 q p)

private theorem ec73359_12445_1_947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_368 q p).1 (ec73359_12445_1_938 q p) ((ec73359_12445_1_222 q p).2.1 ((ec73359_12445_1_173 q p).1 (ec73359_12445_1_935 q p)))

private theorem ec73359_12445_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_670 q p) (ec73359_12445_1_686 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_77 q (ec73359_12445_1_638 q p) (ec73359_12445_1_627 q p) (ec73359_12445_1_670 q p) (ec73359_12445_1_686 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec73359_12445_1_167 q (ec73359_12445_1_638 q p)) (ec73359_12445_1_670 q p) (ec73359_12445_1_694 q p) (ec73359_12445_1_885 q p) (ec73359_12445_1_885 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec73359_12445_1_59 q) (ec73359_12445_1_373 q p) (ec73359_12445_1_488 q p) (ec73359_12445_1_469 q p) (ec73359_12445_1_544 q p) (ec73359_12445_1_471 q p) (ec73359_12445_1_547 q p)) (ec73359_12445_1_621 q p)

private theorem ec73359_12445_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_241 q p) (ec73359_12445_1_239 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_241 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_239 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_368 q p).2.2.2.2.2.2.2.2.2.2.1 (ec73359_12445_1_947 q p)

private theorem ec73359_12445_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_315 (ec73359_12445_1_889 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_315 ec73359_12445_1_312 (ec73359_12445_1_889 q p) (ec73359_12445_1_915 q p)

private theorem ec73359_12445_1_951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_280 (ec73359_12445_1_828 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_280 ec73359_12445_1_312 (ec73359_12445_1_828 q p) (ec73359_12445_1_942 q p)

private theorem ec73359_12445_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_169 (ec73359_12445_1_821 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_169 (ec73359_12445_1_573 q p) (ec73359_12445_1_821 q p) (ec73359_12445_1_943 q p)

private theorem ec73359_12445_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_59 q) (ec73359_12445_1_320 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_367 q p).1 (ec73359_12445_1_944 q p) (ec73359_12445_1_939 q p)

private theorem ec73359_12445_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_264 (ec73359_12445_1_824 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_264 (ec73359_12445_1_106 q p) (ec73359_12445_1_824 q p) (ec73359_12445_1_951 q p)

private theorem ec73359_12445_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (ec73359_12445_1_410 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_187 ec73359_12445_1_142) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_863 q p ec73359_12445_1_142 (ec73359_12445_1_410 q p) (ec73359_12445_1_811 q p) (ec73359_12445_1_952 q p)

private theorem ec73359_12445_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_142 (ec73359_12445_1_811 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_142 (ec73359_12445_1_410 q p) (ec73359_12445_1_811 q p) (ec73359_12445_1_952 q p)

private theorem ec73359_12445_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_322 (ec73359_12445_1_879 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_322 ec73359_12445_1_312 (ec73359_12445_1_879 q p) (ec73359_12445_1_946 q p)

private theorem ec73359_12445_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_463 q p).1 (ec73359_12445_1_947 q p) ((ec73359_12445_1_37 q p).2.1 (ec73359_12445_1_935 q p))

private theorem ec73359_12445_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_411 q p) (ec73359_12445_1_70 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_411 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_70 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12445_1_463 q p).2.2.2.2.2.2.2.2.2.2.1 (ec73359_12445_1_958 q p)

private theorem ec73359_12445_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_304 (ec73359_12445_1_881 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_304 (ec73359_12445_1_648 q p) (ec73359_12445_1_881 q p) (ec73359_12445_1_950 q p)

private theorem ec73359_12445_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_263 (ec73359_12445_1_820 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_263 (ec73359_12445_1_253 q p) (ec73359_12445_1_820 q p) (ec73359_12445_1_954 q p)

private theorem ec73359_12445_1_962 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_129 (ec73359_12445_1_792 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_129 (ec73359_12445_1_544 q p) (ec73359_12445_1_792 q p) (ec73359_12445_1_956 q p)

private theorem ec73359_12445_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_318 (ec73359_12445_1_876 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_318 (ec73359_12445_1_111 q) (ec73359_12445_1_876 q p) (ec73359_12445_1_957 q p)

private theorem ec73359_12445_1_964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_90 (ec73359_12445_1_779 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_90 (ec73359_12445_1_236 q p) (ec73359_12445_1_779 q p) (ec73359_12445_1_962 q p)

private theorem ec73359_12445_1_965 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_250 (ec73359_12445_1_803 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_250 (ec73359_12445_1_508 q p) (ec73359_12445_1_803 q p) (ec73359_12445_1_961 q p)

private theorem ec73359_12445_1_966 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_469 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_84 (ec73359_12445_1_599 q p) ec73359_12445_1_290 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_469 q p) (nat_lit 0) ec73359_12445_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12445_1_625 q p)) (ec73359_12445_1_620 q p (nat_lit 1) (ec73359_12445_1_469 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec73359_12445_1_796 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_625 q p) ec73359_12445_1_176 ec73359_12445_1_198 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_625 q p) ec73359_12445_1_154 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_625 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_299 q p) (nat_lit 0) ec73359_12445_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_625 q p)) (ec73359_12445_1_624 q p ec73359_12445_1_0 (ec73359_12445_1_299 q p) (ec73359_12445_1_500 q p) (ec73359_12445_1_622 q p)) ((ec73359_12445_1_108 q (ec73359_12445_1_237 q p)).1 (ec73359_12445_1_944 q p) (ec73359_12445_1_937 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_625 q p) (ec73359_12445_1_311 q p) (ec73359_12445_1_469 q p) ec73359_12445_1_152 ec73359_12445_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_625 q p) (ec73359_12445_1_299 q p) ec73359_12445_1_120 (nat_lit 16) (ec73359_12445_1_620 q p ec73359_12445_1_0 (ec73359_12445_1_299 q p) (ec73359_12445_1_500 q p) (ec73359_12445_1_622 q p))) (ec73359_12445_1_624 q p (nat_lit 1) (ec73359_12445_1_469 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec73359_12445_1_796 q p)) (ec73359_12445_1_77 q (ec73359_12445_1_373 q p) (ec73359_12445_1_249 q p) (ec73359_12445_1_469 q p) (ec73359_12445_1_311 q p) (ec73359_12445_1_471 q p) (ec73359_12445_1_104 q (ec73359_12445_1_237 q p) (ec73359_12445_1_299 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73359_12445_1_299 q p))) (ec73359_12445_1_650 q p))))

private theorem ec73359_12445_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_294 (ec73359_12445_1_880 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_294 ec73359_12445_1_32 (ec73359_12445_1_880 q p) (ec73359_12445_1_960 q p)

private theorem ec73359_12445_1_968 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_35 (ec73359_12445_1_740 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_35 (ec73359_12445_1_469 q p) (ec73359_12445_1_740 q p) (ec73359_12445_1_964 q p)

private theorem ec73359_12445_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_235 (ec73359_12445_1_793 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_235 (ec73359_12445_1_244 q p) (ec73359_12445_1_793 q p) (ec73359_12445_1_965 q p)

private theorem ec73359_12445_1_970 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_308 (ec73359_12445_1_839 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_308 (ec73359_12445_1_423 q p) (ec73359_12445_1_839 q p) (ec73359_12445_1_963 q p)

private theorem ec73359_12445_1_971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_187 ec73359_12445_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_863 q p ec73359_12445_1_2 (ec73359_12445_1_670 q p) (ec73359_12445_1_520 q p) (ec73359_12445_1_968 q p)

private theorem ec73359_12445_1_972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) ec73359_12445_1_2 (ec73359_12445_1_520 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_862 q p ec73359_12445_1_2 (ec73359_12445_1_670 q p) (ec73359_12445_1_520 q p) (ec73359_12445_1_968 q p)

private theorem ec73359_12445_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_214 (ec73359_12445_1_763 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_214 (ec73359_12445_1_424 q p) (ec73359_12445_1_763 q p) (ec73359_12445_1_969 q p)

private theorem ec73359_12445_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_284 (ec73359_12445_1_878 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_284 (ec73359_12445_1_111 q) (ec73359_12445_1_878 q p) (ec73359_12445_1_967 q p)

private theorem ec73359_12445_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (ec73359_12445_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_187 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_863 q p (nat_lit 1) (ec73359_12445_1_491 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3664)) (ec73359_12445_1_972 q p)

private theorem ec73359_12445_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_491 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_187 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_864 q p (nat_lit 1) (ec73359_12445_1_491 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3664)) (ec73359_12445_1_972 q p)

private theorem ec73359_12445_1_977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) ec73359_12445_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) (Nat.add ec73359_12445_1_172 ec73359_12445_1_395) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_789 q p ec73359_12445_1_172 ec73359_12445_1_395 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_786 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_469 q p) (nat_lit 0) ec73359_12445_1_151 (ec73359_12445_1_788 q p) (ec73359_12445_1_784 q p ec73359_12445_1_16 (ec73359_12445_1_469 q p) (ec73359_12445_1_682 q p) (ec73359_12445_1_882 q p)) (ec73359_12445_1_966 q p))

private theorem ec73359_12445_1_978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_116 q (ec73359_12445_1_331 q p)) ec73359_12445_1_708 → @Eq Real (ec73359_12445_1_423 q p) (ec73359_12445_1_116 q (ec73359_12445_1_331 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_554 ec73359_12445_1_708) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_899 q p (ec73359_12445_1_423 q p) (ec73359_12445_1_116 q (ec73359_12445_1_331 q p)) ec73359_12445_1_554 ec73359_12445_1_708 (ec73359_12445_1_890 q p ec73359_12445_1_308 (ec73359_12445_1_423 q p) (ec73359_12445_1_839 q p) (ec73359_12445_1_963 q p))

private theorem ec73359_12445_1_979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (ec73359_12445_1_236 q p) ec73359_12445_1_252 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p)) (Nat.add ec73359_12445_1_213 ec73359_12445_1_252) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_868 q p (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p) ec73359_12445_1_213 ec73359_12445_1_252 (ec73359_12445_1_971 q p)

private theorem ec73359_12445_1_980 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_106 q p)) ec73359_12445_1_482 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p))) (Nat.add ec73359_12445_1_439 ec73359_12445_1_482) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_846 q p (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p) ec73359_12445_1_439 ec73359_12445_1_482 (ec73359_12445_1_845 q p ec73359_12445_1_214 (ec73359_12445_1_424 q p) (ec73359_12445_1_763 q p) (ec73359_12445_1_969 q p))

private theorem ec73359_12445_1_981 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) ec73359_12445_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_203) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_203 ec73359_12445_1_25 (ec73359_12445_1_743 q p) (ec73359_12445_1_973 q p)

private theorem ec73359_12445_1_982 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_203) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_203 ec73359_12445_1_25 (ec73359_12445_1_743 q p) (ec73359_12445_1_973 q p)

private theorem ec73359_12445_1_983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_203 (ec73359_12445_1_743 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_203 ec73359_12445_1_25 (ec73359_12445_1_743 q p) (ec73359_12445_1_973 q p)

private theorem ec73359_12445_1_984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (ec73359_12445_1_686 q p) ec73359_12445_1_398 → @Eq Real (ec73359_12445_1_670 q p) (ec73359_12445_1_686 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_212 ec73359_12445_1_398) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_866 q p (ec73359_12445_1_670 q p) (ec73359_12445_1_686 q p) ec73359_12445_1_212 ec73359_12445_1_398 (ec73359_12445_1_864 q p ec73359_12445_1_2 (ec73359_12445_1_670 q p) (ec73359_12445_1_520 q p) (ec73359_12445_1_968 q p))

private theorem ec73359_12445_1_985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_295 (ec73359_12445_1_837 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_295 (ec73359_12445_1_59 q) (ec73359_12445_1_837 q p) (ec73359_12445_1_970 q p)

private theorem ec73359_12445_1_986 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_59 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_295 (ec73359_12445_1_59 q) (ec73359_12445_1_837 q p) (ec73359_12445_1_970 q p)

private theorem ec73359_12445_1_987 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_59 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_295 (ec73359_12445_1_59 q) (ec73359_12445_1_837 q p) (ec73359_12445_1_970 q p)

private theorem ec73359_12445_1_988 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p))) (Nat.mul (nat_lit 2) ec73359_12445_1_243) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3664) ec73359_12445_1_187 (Nat.add (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec73359_12445_1_243) ec73359_12445_1_213)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) s → @LE.le Real Real.instLE (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p) (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p)) ec73359_12445_1_213 (Nat.mul (nat_lit 2) ec73359_12445_1_243) (ec73359_12445_1_971 q p)

private theorem ec73359_12445_1_989 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add (nat_lit 0) ec73359_12445_1_265) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_870 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_410 q p) (nat_lit 0) ec73359_12445_1_265 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_860 q p)) (ec73359_12445_1_955 q p) (ec73359_12445_1_953 q p)

private theorem ec73359_12445_1_990 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_25)) (Nat.mul (nat_lit 4) ec73359_12445_1_432) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_852 q p ec73359_12445_1_25 ec73359_12445_1_432 (nat_lit 4) (ec73359_12445_1_982 q p)

private theorem ec73359_12445_1_991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (ec73359_12445_1_578 q p) ec73359_12445_1_287 → @Eq Real (ec73359_12445_1_578 q p) (ec73359_12445_1_491 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_201 ec73359_12445_1_287) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_860 q p) (ec73359_12445_1_491 q p) (ec73359_12445_1_578 q p) ec73359_12445_1_201 ec73359_12445_1_287 (ec73359_12445_1_976 q p)

private theorem ec73359_12445_1_992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_404 q p) ec73359_12445_1_510 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_111 q) (ec73359_12445_1_404 q p)) (Nat.add ec73359_12445_1_532 ec73359_12445_1_510) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_922 q p (ec73359_12445_1_111 q) (ec73359_12445_1_404 q p) ec73359_12445_1_532 ec73359_12445_1_510 (ec73359_12445_1_913 q p ec73359_12445_1_284 (ec73359_12445_1_111 q) (ec73359_12445_1_878 q p) (ec73359_12445_1_967 q p))

private theorem ec73359_12445_1_993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_648 q p)) ec73359_12445_1_545 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_111 q) (ec73359_12445_1_648 q p))) (Nat.add ec73359_12445_1_534 ec73359_12445_1_545) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_918 q p (ec73359_12445_1_111 q) (ec73359_12445_1_648 q p) ec73359_12445_1_534 ec73359_12445_1_545 (ec73359_12445_1_911 q p ec73359_12445_1_284 (ec73359_12445_1_111 q) (ec73359_12445_1_878 q p) (ec73359_12445_1_967 q p))

private theorem ec73359_12445_1_994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_185) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_185 ec73359_12445_1_27 (ec73359_12445_1_724 q p) (ec73359_12445_1_983 q p)

private theorem ec73359_12445_1_995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) ec73359_12445_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_185) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_185 ec73359_12445_1_27 (ec73359_12445_1_724 q p) (ec73359_12445_1_983 q p)

private theorem ec73359_12445_1_996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_185 (ec73359_12445_1_724 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_185 ec73359_12445_1_27 (ec73359_12445_1_724 q p) (ec73359_12445_1_983 q p)

private theorem ec73359_12445_1_997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec73359_12445_1_275) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_867 q p ec73359_12445_1_275 Bool.true (nat_lit 255) (ec73359_12445_1_989 q p)

private theorem ec73359_12445_1_998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_678 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_277) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_277 (ec73359_12445_1_678 q p) (ec73359_12445_1_836 q p) (ec73359_12445_1_974 q p)

private theorem ec73359_12445_1_999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_277 (ec73359_12445_1_836 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_277 (ec73359_12445_1_678 q p) (ec73359_12445_1_836 q p) (ec73359_12445_1_974 q p)

private theorem ec73359_12445_1_1000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_678 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_277) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_277 (ec73359_12445_1_678 q p) (ec73359_12445_1_836 q p) (ec73359_12445_1_974 q p)

private theorem ec73359_12445_1_1001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_103 ec73359_12445_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_59 q) ec73359_12445_1_103) (Nat.add ec73359_12445_1_551 ec73359_12445_1_376) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_903 q p (ec73359_12445_1_59 q) ec73359_12445_1_103 ec73359_12445_1_551 ec73359_12445_1_376 (ec73359_12445_1_987 q p)

private theorem ec73359_12445_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_26) ec73359_12445_1_447 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_59 q) ec73359_12445_1_26)) (Nat.add ec73359_12445_1_548 ec73359_12445_1_447) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_904 q p (ec73359_12445_1_59 q) ec73359_12445_1_26 ec73359_12445_1_548 ec73359_12445_1_447 (ec73359_12445_1_986 q p)

private theorem ec73359_12445_1_1003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_29) ec73359_12445_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29)) (Nat.add ec73359_12445_1_443 ec73359_12445_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_846 q p ec73359_12445_1_57 ec73359_12445_1_29 ec73359_12445_1_443 ec73359_12445_1_391 (ec73359_12445_1_990 q p)

private theorem ec73359_12445_1_1004 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_12445_1_27) (Nat.mul (nat_lit 256) ec73359_12445_1_409) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_847 q p ec73359_12445_1_27 ec73359_12445_1_409 (nat_lit 256) (ec73359_12445_1_995 q p)

private theorem ec73359_12445_1_1005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_27)) (Nat.mul (nat_lit 4) ec73359_12445_1_415) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_852 q p ec73359_12445_1_27 ec73359_12445_1_415 (nat_lit 4) (ec73359_12445_1_994 q p)

private theorem ec73359_12445_1_1006 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_774 q p) (Nat.add ec73359_12445_1_293 ec73359_12445_1_155) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_774 q p) ec73359_12445_1_293 ec73359_12445_1_155 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_774 q p) (ec73359_12445_1_627 q p) (ec73359_12445_1_638 q p) ec73359_12445_1_217 ec73359_12445_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12445_1_774 q p) (ec73359_12445_1_373 q p) (ec73359_12445_1_488 q p) ec73359_12445_1_114 ec73359_12445_1_148 (ec73359_12445_1_777 q p (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_12445_1_914 q p)) (ec73359_12445_1_777 q p ec73359_12445_1_16 (ec73359_12445_1_488 q p) (ec73359_12445_1_419 q p) (ec73359_12445_1_871 q p))) (ec73359_12445_1_776 q p ec73359_12445_1_44 (ec73359_12445_1_638 q p) (ec73359_12445_1_655 q p) (ec73359_12445_1_773 q p)) (ec73359_12445_1_621 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12445_1_774 q p) (ec73359_12445_1_387 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_131 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_12445_1_774 q p) (ec73359_12445_1_373 q p) ec73359_12445_1_131 (ec73359_12445_1_776 q p (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_12445_1_914 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12445_1_774 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec73359_12445_1_21 (ec73359_12445_1_421 q p) (Nat.add (nat_lit 0) ec73359_12445_1_42) (ec73359_12445_1_387 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_21 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec73359_12445_1_21 (ec73359_12445_1_421 q p) (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec73359_12445_1_450 q p)) (ec73359_12445_1_462 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_459 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_373 q p) (nat_lit 0) ec73359_12445_1_42 (ec73359_12445_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec73359_12445_1_21 (ec73359_12445_1_421 q p) (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec73359_12445_1_450 q p)) (ec73359_12445_1_84 (ec73359_12445_1_553 q p) ec73359_12445_1_290 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_373 q p) (nat_lit 0) ec73359_12445_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12445_1_564 q p)) (ec73359_12445_1_565 q p (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec73359_12445_1_770 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_564 q p) ec73359_12445_1_176 ec73359_12445_1_198 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_564 q p) ec73359_12445_1_154 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_564 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_237 q p) (nat_lit 0) ec73359_12445_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_564 q p)) (ec73359_12445_1_567 q p ec73359_12445_1_0 (ec73359_12445_1_237 q p) (ec73359_12445_1_422 q p) (ec73359_12445_1_568 q p)) (ec73359_12445_1_937 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_564 q p) (ec73359_12445_1_249 q p) (ec73359_12445_1_373 q p) ec73359_12445_1_152 ec73359_12445_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_564 q p) (ec73359_12445_1_237 q p) ec73359_12445_1_120 (nat_lit 16) (ec73359_12445_1_565 q p ec73359_12445_1_0 (ec73359_12445_1_237 q p) (ec73359_12445_1_422 q p) (ec73359_12445_1_568 q p))) (ec73359_12445_1_567 q p (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec73359_12445_1_770 q p)) (ec73359_12445_1_650 q p)))))))

private theorem ec73359_12445_1_1007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_180 (ec73359_12445_1_715 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_180 ec73359_12445_1_29 (ec73359_12445_1_715 q p) (ec73359_12445_1_996 q p)

private theorem ec73359_12445_1_1008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_180) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_180 ec73359_12445_1_29 (ec73359_12445_1_715 q p) (ec73359_12445_1_996 q p)

private theorem ec73359_12445_1_1009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) ec73359_12445_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_180) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_180 ec73359_12445_1_29 (ec73359_12445_1_715 q p) (ec73359_12445_1_996 q p)

private theorem ec73359_12445_1_1010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_106 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_283) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_283 (ec73359_12445_1_106 q p) (ec73359_12445_1_834 q p) (ec73359_12445_1_985 q p)

private theorem ec73359_12445_1_1011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_106 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_283) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_283 (ec73359_12445_1_106 q p) (ec73359_12445_1_834 q p) (ec73359_12445_1_985 q p)

private theorem ec73359_12445_1_1012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_283 (ec73359_12445_1_834 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_283 (ec73359_12445_1_106 q p) (ec73359_12445_1_834 q p) (ec73359_12445_1_985 q p)

private theorem ec73359_12445_1_1013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_29 ec73359_12445_1_397 → @Eq Real ec73359_12445_1_29 ec73359_12445_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_434 ec73359_12445_1_397) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p ec73359_12445_1_68 ec73359_12445_1_29 ec73359_12445_1_434 ec73359_12445_1_397 (ec73359_12445_1_1005 q p)

private theorem ec73359_12445_1_1014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_544 q p) (ec73359_12445_1_429 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_260 ec73359_12445_1_274) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_866 q p (ec73359_12445_1_544 q p) (ec73359_12445_1_429 q p) ec73359_12445_1_260 ec73359_12445_1_274 (ec73359_12445_1_864 q p ec73359_12445_1_129 (ec73359_12445_1_544 q p) (ec73359_12445_1_792 q p) (ec73359_12445_1_956 q p)) (ec73359_12445_1_872 q p (ec73359_12445_1_410 q p) ec73359_12445_1_265 (nat_lit 16) (ec73359_12445_1_955 q p))

private theorem ec73359_12445_1_1015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_165) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_165 ec73359_12445_1_30 (ec73359_12445_1_697 q p) (ec73359_12445_1_1007 q p)

private theorem ec73359_12445_1_1016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) ec73359_12445_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_165) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_165 ec73359_12445_1_30 (ec73359_12445_1_697 q p) (ec73359_12445_1_1007 q p)

private theorem ec73359_12445_1_1017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_165 (ec73359_12445_1_697 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_165 ec73359_12445_1_30 (ec73359_12445_1_697 q p) (ec73359_12445_1_1007 q p)

private theorem ec73359_12445_1_1018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_478 q p) ec73359_12445_1_242) ec73359_12445_1_632 → @LE.le Real Real.instLE (ec73359_12445_1_678 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_478 q p) ec73359_12445_1_242) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_525 ec73359_12445_1_632) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_917 q p (ec73359_12445_1_678 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_478 q p) ec73359_12445_1_242) ec73359_12445_1_525 ec73359_12445_1_632 (ec73359_12445_1_998 q p)

private theorem ec73359_12445_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_267 (ec73359_12445_1_825 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_267 (ec73359_12445_1_509 q p) (ec73359_12445_1_825 q p) (ec73359_12445_1_999 q p)

private theorem ec73359_12445_1_1020 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_509 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_267) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_267 (ec73359_12445_1_509 q p) (ec73359_12445_1_825 q p) (ec73359_12445_1_999 q p)

private theorem ec73359_12445_1_1021 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_267) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_267 (ec73359_12445_1_509 q p) (ec73359_12445_1_825 q p) (ec73359_12445_1_999 q p)

private theorem ec73359_12445_1_1022 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_260 ec73359_12445_1_274) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1014 q p (ec73359_12445_1_77 q (ec73359_12445_1_488 q p) (ec73359_12445_1_330 q p) (ec73359_12445_1_544 q p) (ec73359_12445_1_429 q p) (ec73359_12445_1_547 q p) (ec73359_12445_1_104 q (ec73359_12445_1_320 q p) (ec73359_12445_1_410 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73359_12445_1_410 q p))) (ec73359_12445_1_718 q p))

private theorem ec73359_12445_1_1023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_253 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_278) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_278 (ec73359_12445_1_253 q p) (ec73359_12445_1_826 q p) (ec73359_12445_1_1012 q p)

private theorem ec73359_12445_1_1024 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_253 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_278) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_278 (ec73359_12445_1_253 q p) (ec73359_12445_1_826 q p) (ec73359_12445_1_1012 q p)

private theorem ec73359_12445_1_1025 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_278 (ec73359_12445_1_826 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_278 (ec73359_12445_1_253 q p) (ec73359_12445_1_826 q p) (ec73359_12445_1_1012 q p)

private theorem ec73359_12445_1_1026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (ec73359_12445_1_41 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_153) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_153 (ec73359_12445_1_41 q p) (ec73359_12445_1_658 q p) (ec73359_12445_1_1017 q p)

private theorem ec73359_12445_1_1027 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_41 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_153) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_153 (ec73359_12445_1_41 q p) (ec73359_12445_1_658 q p) (ec73359_12445_1_1017 q p)

private theorem ec73359_12445_1_1028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_153 (ec73359_12445_1_658 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_153 (ec73359_12445_1_41 q p) (ec73359_12445_1_658 q p) (ec73359_12445_1_1017 q p)

private theorem ec73359_12445_1_1029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_312 ec73359_12445_1_494 → @Eq Real ec73359_12445_1_312 ec73359_12445_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_381 ec73359_12445_1_494) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p ec73359_12445_1_30 ec73359_12445_1_312 ec73359_12445_1_381 ec73359_12445_1_494 (ec73359_12445_1_1015 q p)

private theorem ec73359_12445_1_1030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec73359_12445_1_454) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_867 q p ec73359_12445_1_454 Bool.false (nat_lit 31) (ec73359_12445_1_1022 q p)

private theorem ec73359_12445_1_1031 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_12445_1_488 q p) (ec73359_12445_1_638 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_769 q p) (Nat.add ec73359_12445_1_293 ec73359_12445_1_155) (ec73359_12445_1_488 q p) (ec73359_12445_1_638 q p) ec73359_12445_1_151 ec73359_12445_1_168 (ec73359_12445_1_776 q p ec73359_12445_1_16 (ec73359_12445_1_488 q p) (ec73359_12445_1_419 q p) (ec73359_12445_1_871 q p)) (ec73359_12445_1_777 q p ec73359_12445_1_44 (ec73359_12445_1_638 q p) (ec73359_12445_1_655 q p) (ec73359_12445_1_773 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec73359_12445_1_1006 q p)

private theorem ec73359_12445_1_1032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_41 q p))) ec73359_12445_1_364 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_851 q p (ec73359_12445_1_41 q p) ec73359_12445_1_364 (ec73359_12445_1_1026 q p)

private theorem ec73359_12445_1_1033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 110) (ec73359_12445_1_41 q p))) (Nat.mul (nat_lit 110) ec73359_12445_1_359) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_852 q p (ec73359_12445_1_41 q p) ec73359_12445_1_359 (nat_lit 110) (ec73359_12445_1_1027 q p)

private theorem ec73359_12445_1_1034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec73359_12445_1_41 q p)) (Nat.mul (nat_lit 45) ec73359_12445_1_364) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_859 q p (nat_lit 45) (ec73359_12445_1_1026 q p)

private theorem ec73359_12445_1_1035 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_12445_1_41 q p)) (Nat.mul (nat_lit 60) ec73359_12445_1_364) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_859 q p (nat_lit 60) (ec73359_12445_1_1026 q p)

private theorem ec73359_12445_1_1036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_123 (ec73359_12445_1_580 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_123 (ec73359_12445_1_221 q p) (ec73359_12445_1_580 q p) (ec73359_12445_1_1028 q p)

private theorem ec73359_12445_1_1037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_221 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_123 (ec73359_12445_1_221 q p) (ec73359_12445_1_580 q p) (ec73359_12445_1_1028 q p)

private theorem ec73359_12445_1_1038 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (ec73359_12445_1_221 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_123 (ec73359_12445_1_221 q p) (ec73359_12445_1_580 q p) (ec73359_12445_1_1028 q p)

private theorem ec73359_12445_1_1039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p))) (Nat.add ec73359_12445_1_439 ec73359_12445_1_482) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_980 q p (ec73359_12445_1_845 q p ec73359_12445_1_264 (ec73359_12445_1_106 q p) (ec73359_12445_1_824 q p) (ec73359_12445_1_951 q p))

private theorem ec73359_12445_1_1040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_648 q p) ec73359_12445_1_543 → @LE.le Real Real.instLE (ec73359_12445_1_509 q p) (ec73359_12445_1_648 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_519 ec73359_12445_1_543) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_917 q p (ec73359_12445_1_509 q p) (ec73359_12445_1_648 q p) ec73359_12445_1_519 ec73359_12445_1_543 (ec73359_12445_1_1020 q p)

private theorem ec73359_12445_1_1041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_404 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_258) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_258 (ec73359_12445_1_404 q p) (ec73359_12445_1_817 q p) (ec73359_12445_1_1019 q p)

private theorem ec73359_12445_1_1042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_404 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_258) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_258 (ec73359_12445_1_404 q p) (ec73359_12445_1_817 q p) (ec73359_12445_1_1019 q p)

private theorem ec73359_12445_1_1043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_258 (ec73359_12445_1_817 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_258 (ec73359_12445_1_404 q p) (ec73359_12445_1_817 q p) (ec73359_12445_1_1019 q p)

private theorem ec73359_12445_1_1044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_244 q p) (ec73359_12445_1_253 q p))) (Nat.add ec73359_12445_1_452 ec73359_12445_1_476) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_846 q p (ec73359_12445_1_244 q p) (ec73359_12445_1_253 q p) ec73359_12445_1_452 ec73359_12445_1_476 (ec73359_12445_1_845 q p ec73359_12445_1_235 (ec73359_12445_1_244 q p) (ec73359_12445_1_793 q p) (ec73359_12445_1_965 q p)) (ec73359_12445_1_845 q p ec73359_12445_1_263 (ec73359_12445_1_253 q p) (ec73359_12445_1_820 q p) (ec73359_12445_1_954 q p))

private theorem ec73359_12445_1_1045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) ec73359_12445_1_289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_470 ec73359_12445_1_289) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_865 q p ec73359_12445_1_470 ec73359_12445_1_289 Bool.false Bool.true (ec73359_12445_1_1030 q p)

private theorem ec73359_12445_1_1046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_469 q p) (ec73359_12445_1_544 q p)) (Nat.add ec73359_12445_1_233 ec73359_12445_1_259) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_868 q p (ec73359_12445_1_469 q p) (ec73359_12445_1_544 q p) ec73359_12445_1_233 ec73359_12445_1_259 (ec73359_12445_1_863 q p ec73359_12445_1_35 (ec73359_12445_1_469 q p) (ec73359_12445_1_740 q p) (ec73359_12445_1_964 q p)) (ec73359_12445_1_863 q p ec73359_12445_1_129 (ec73359_12445_1_544 q p) (ec73359_12445_1_792 q p) (ec73359_12445_1_956 q p))

private theorem ec73359_12445_1_1047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_508 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_268) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_268 (ec73359_12445_1_508 q p) (ec73359_12445_1_818 q p) (ec73359_12445_1_1025 q p)

private theorem ec73359_12445_1_1048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_268 (ec73359_12445_1_818 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_268 (ec73359_12445_1_508 q p) (ec73359_12445_1_818 q p) (ec73359_12445_1_1025 q p)

private theorem ec73359_12445_1_1049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_508 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_268) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_268 (ec73359_12445_1_508 q p) (ec73359_12445_1_818 q p) (ec73359_12445_1_1025 q p)

private theorem ec73359_12445_1_1050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_225 q p) ec73359_12445_1_316 → @Eq Real (ec73359_12445_1_225 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 110) (ec73359_12445_1_41 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_380 ec73359_12445_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 110) (ec73359_12445_1_41 q p)) (ec73359_12445_1_225 q p) ec73359_12445_1_380 ec73359_12445_1_316 (ec73359_12445_1_1033 q p)

private theorem ec73359_12445_1_1051 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_106 q p) ec73359_12445_1_486 → @Eq Real (ec73359_12445_1_106 q p) (ec73359_12445_1_60 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_364 ec73359_12445_1_486) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p (ec73359_12445_1_60 q p) (ec73359_12445_1_106 q p) ec73359_12445_1_364 ec73359_12445_1_486 (ec73359_12445_1_1032 q p)

private theorem ec73359_12445_1_1052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_221 q p))) ec73359_12445_1_349 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_851 q p (ec73359_12445_1_221 q p) ec73359_12445_1_349 (ec73359_12445_1_1038 q p)

private theorem ec73359_12445_1_1053 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_85 ec73359_12445_1_216 (ec73359_12445_1_506 q p) (ec73359_12445_1_1036 q p)

private theorem ec73359_12445_1_1054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_85 (ec73359_12445_1_506 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_85 ec73359_12445_1_216 (ec73359_12445_1_506 q p) (ec73359_12445_1_1036 q p)

private theorem ec73359_12445_1_1055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) ec73359_12445_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_85 ec73359_12445_1_216 (ec73359_12445_1_506 q p) (ec73359_12445_1_1036 q p)

private theorem ec73359_12445_1_1056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_92 q p) ec73359_12445_1_385 → @Eq Real (ec73359_12445_1_221 q p) (ec73359_12445_1_92 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_345 ec73359_12445_1_385) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_849 q p (ec73359_12445_1_221 q p) (ec73359_12445_1_92 q p) ec73359_12445_1_345 ec73359_12445_1_385 (ec73359_12445_1_1037 q p)

private theorem ec73359_12445_1_1057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_578 q p) (ec73359_12445_1_491 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_201 ec73359_12445_1_287) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_991 q p (ec73359_12445_1_872 q p (ec73359_12445_1_573 q p) ec73359_12445_1_276 (nat_lit 4) (ec73359_12445_1_863 q p ec73359_12445_1_169 (ec73359_12445_1_573 q p) (ec73359_12445_1_821 q p) (ec73359_12445_1_943 q p)))

private theorem ec73359_12445_1_1058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_508 q p) ec73359_12445_1_465 → @Eq Real (ec73359_12445_1_508 q p) (ec73359_12445_1_479 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_647 ec73359_12445_1_465) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p (ec73359_12445_1_479 q p) (ec73359_12445_1_508 q p) ec73359_12445_1_647 ec73359_12445_1_465 (ec73359_12445_1_1039 q p)

private theorem ec73359_12445_1_1059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_424 q p) ec73359_12445_1_444 → @Eq Real (ec73359_12445_1_424 q p) (ec73359_12445_1_400 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_645 ec73359_12445_1_444) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p (ec73359_12445_1_400 q p) (ec73359_12445_1_424 q p) ec73359_12445_1_645 ec73359_12445_1_444 (ec73359_12445_1_1044 q p)

private theorem ec73359_12445_1_1060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_50 (ec73359_12445_1_218 q p) (ec73359_12445_1_310 q p) (ec73359_12445_1_1054 q p)

private theorem ec73359_12445_1_1061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (ec73359_12445_1_218 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_50 (ec73359_12445_1_218 q p) (ec73359_12445_1_310 q p) (ec73359_12445_1_1054 q p)

private theorem ec73359_12445_1_1062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_50 (ec73359_12445_1_310 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_50 (ec73359_12445_1_218 q p) (ec73359_12445_1_310 q p) (ec73359_12445_1_1054 q p)

private theorem ec73359_12445_1_1063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_216) (Nat.mul (nat_lit 4) ec73359_12445_1_338) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_875 q p (nat_lit 4) (ec73359_12445_1_1055 q p)

private theorem ec73359_12445_1_1064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_12445_1_216) (Nat.mul (nat_lit 100) ec73359_12445_1_338) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_875 q p (nat_lit 100) (ec73359_12445_1_1055 q p)

private theorem ec73359_12445_1_1065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_12445_1_216)) (Nat.mul (nat_lit 594) ec73359_12445_1_337) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_852 q p ec73359_12445_1_216 ec73359_12445_1_337 (nat_lit 594) (ec73359_12445_1_1053 q p)

private theorem ec73359_12445_1_1066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_25 ec73359_12445_1_433 → @Eq Real ec73359_12445_1_25 ec73359_12445_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_337 ec73359_12445_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p ec73359_12445_1_216 ec73359_12445_1_25 ec73359_12445_1_337 ec73359_12445_1_433 (ec73359_12445_1_1053 q p)

private theorem ec73359_12445_1_1067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_253 q p) ec73359_12445_1_477 → @Eq Real (ec73359_12445_1_253 q p) (ec73359_12445_1_232 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_349 ec73359_12445_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p (ec73359_12445_1_232 q p) (ec73359_12445_1_253 q p) ec73359_12445_1_349 ec73359_12445_1_477 (ec73359_12445_1_1052 q p)

private theorem ec73359_12445_1_1068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) (Nat.add ec73359_12445_1_182 ec73359_12445_1_292) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_789 q p ec73359_12445_1_182 ec73359_12445_1_292 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12445_1_786 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_544 q p) (nat_lit 0) ec73359_12445_1_171 (ec73359_12445_1_788 q p) (ec73359_12445_1_784 q p ec73359_12445_1_44 (ec73359_12445_1_544 q p) (ec73359_12445_1_737 q p) (ec73359_12445_1_783 q p)) ((ec73359_12445_1_108 q (ec73359_12445_1_488 q p)).2.2.2.2.1 (ec73359_12445_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 68) ec73359_12445_1_33 (ec73359_12445_1_630 q p) ec73359_12445_1_290 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_488 q p) (nat_lit 0) ec73359_12445_1_91 (ec73359_12445_1_651 q p) (ec73359_12445_1_827 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec73359_12445_1_709 q p Bool.false Bool.false (ec73359_12445_1_679 q p Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12445_1_649 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_320 q p) (nat_lit 0) ec73359_12445_1_132 (ec73359_12445_1_653 q p) (ec73359_12445_1_801 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec73359_12445_1_241 q p) ec73359_12445_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)) (ec73359_12445_1_933 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_786 q p) (ec73359_12445_1_686 q p) (ec73359_12445_1_670 q p) ec73359_12445_1_255 ec73359_12445_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12445_1_786 q p) (ec73359_12445_1_469 q p) (ec73359_12445_1_544 q p) ec73359_12445_1_148 ec73359_12445_1_168 (ec73359_12445_1_787 q p ec73359_12445_1_16 (ec73359_12445_1_469 q p) (ec73359_12445_1_682 q p) (ec73359_12445_1_882 q p)) (ec73359_12445_1_787 q p ec73359_12445_1_44 (ec73359_12445_1_544 q p) (ec73359_12445_1_737 q p) (ec73359_12445_1_783 q p))) (ec73359_12445_1_784 q p (nat_lit 1) (ec73359_12445_1_670 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_12445_1_932 q p)) (ec73359_12445_1_948 q p))

private theorem ec73359_12445_1_1069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_246 q p) ec73359_12445_1_32) ec73359_12445_1_681 → @Eq Real (ec73359_12445_1_404 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_246 q p) ec73359_12445_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_517 ec73359_12445_1_681) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_921 q p (ec73359_12445_1_404 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_246 q p) ec73359_12445_1_32) ec73359_12445_1_517 ec73359_12445_1_681 (ec73359_12445_1_1042 q p)

private theorem ec73359_12445_1_1070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_248 (ec73359_12445_1_799 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_248 (ec73359_12445_1_478 q p) (ec73359_12445_1_799 q p) (ec73359_12445_1_1043 q p)

private theorem ec73359_12445_1_1071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_478 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_248) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_248 (ec73359_12445_1_478 q p) (ec73359_12445_1_799 q p) (ec73359_12445_1_1043 q p)

private theorem ec73359_12445_1_1072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_478 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_248) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_248 (ec73359_12445_1_478 q p) (ec73359_12445_1_799 q p) (ec73359_12445_1_1043 q p)

private theorem ec73359_12445_1_1073 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12445_1_431 q p) (ec73359_12445_1_491 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_273 ec73359_12445_1_200) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_870 q p (ec73359_12445_1_431 q p) (ec73359_12445_1_491 q p) ec73359_12445_1_273 ec73359_12445_1_200 (ec73359_12445_1_869 q p (ec73359_12445_1_410 q p) ec73359_12445_1_266 (nat_lit 256) (ec73359_12445_1_864 q p ec73359_12445_1_142 (ec73359_12445_1_410 q p) (ec73359_12445_1_811 q p) (ec73359_12445_1_952 q p))) (ec73359_12445_1_975 q p)

private theorem ec73359_12445_1_1074 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_111 q) (ec73359_12445_1_648 q p))) (Nat.add ec73359_12445_1_534 ec73359_12445_1_545) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_993 q p (ec73359_12445_1_911 q p ec73359_12445_1_304 (ec73359_12445_1_648 q p) (ec73359_12445_1_881 q p) (ec73359_12445_1_950 q p))

private theorem ec73359_12445_1_1075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_244 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_257) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_257 (ec73359_12445_1_244 q p) (ec73359_12445_1_809 q p) (ec73359_12445_1_1048 q p)

private theorem ec73359_12445_1_1076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_244 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_257) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_257 (ec73359_12445_1_244 q p) (ec73359_12445_1_809 q p) (ec73359_12445_1_1048 q p)

private theorem ec73359_12445_1_1077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_257 (ec73359_12445_1_809 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_257 (ec73359_12445_1_244 q p) (ec73359_12445_1_809 q p) (ec73359_12445_1_1048 q p)

private theorem ec73359_12445_1_1078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_225 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 ec73359_12445_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p ec73359_12445_1_13 (ec73359_12445_1_225 q p) ec73359_12445_1_143 (ec73359_12445_1_1062 q p)

private theorem ec73359_12445_1_1079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (ec73359_12445_1_225 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 ec73359_12445_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p ec73359_12445_1_13 (ec73359_12445_1_225 q p) ec73359_12445_1_143 (ec73359_12445_1_1062 q p)

private theorem ec73359_12445_1_1080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) ec73359_12445_1_13 ec73359_12445_1_143 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_843 q p ec73359_12445_1_13 (ec73359_12445_1_225 q p) ec73359_12445_1_143 (ec73359_12445_1_1062 q p)

private theorem ec73359_12445_1_1081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_218 q p))) ec73359_12445_1_323 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_851 q p (ec73359_12445_1_218 q p) ec73359_12445_1_323 (ec73359_12445_1_1061 q p)

private theorem ec73359_12445_1_1082 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_75 q p) ec73359_12445_1_379 → @Eq Real (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_324 ec73359_12445_1_379) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_849 q p (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) ec73359_12445_1_324 ec73359_12445_1_379 (ec73359_12445_1_1060 q p)

private theorem ec73359_12445_1_1083 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_63 ec73359_12445_1_425 → @LE.le Real Real.instLE ec73359_12445_1_234 ec73359_12445_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_347 ec73359_12445_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_853 q p ec73359_12445_1_234 ec73359_12445_1_63 ec73359_12445_1_347 ec73359_12445_1_425 (ec73359_12445_1_1065 q p)

private theorem ec73359_12445_1_1084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_312 ec73359_12445_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_381 ec73359_12445_1_494) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1029 q p (ec73359_12445_1_844 q p ec73359_12445_1_280 ec73359_12445_1_312 (ec73359_12445_1_828 q p) (ec73359_12445_1_942 q p))

private theorem ec73359_12445_1_1085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_860 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p)) (Nat.add ec73359_12445_1_213 ec73359_12445_1_252) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_979 q p (ec73359_12445_1_863 q p ec73359_12445_1_90 (ec73359_12445_1_236 q p) (ec73359_12445_1_779 q p) (ec73359_12445_1_962 q p))

private theorem ec73359_12445_1_1086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_381 ec73359_12445_1_494) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1084 q p ec73359_12445_1_518

private theorem ec73359_12445_1_1087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_845 q p (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 800068)) (ec73359_12445_1_1080 q p)

private theorem ec73359_12445_1_1088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) ec73359_12445_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_844 q p (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 800068)) (ec73359_12445_1_1080 q p)

private theorem ec73359_12445_1_1089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (ec73359_12445_1_244 q p) ec73359_12445_1_448 → @Eq Real (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_323 ec73359_12445_1_448) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p (ec73359_12445_1_230 q p) (ec73359_12445_1_244 q p) ec73359_12445_1_323 ec73359_12445_1_448 (ec73359_12445_1_1081 q p)

private theorem ec73359_12445_1_1090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_244 q p)) (Nat.mul (nat_lit 2) ec73359_12445_1_529) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_895 q p (ec73359_12445_1_244 q p) ec73359_12445_1_529 (nat_lit 2) (ec73359_12445_1_1076 q p)

private theorem ec73359_12445_1_1091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_242 ec73359_12445_1_374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_478 q p) ec73359_12445_1_242) (Nat.add ec73359_12445_1_504 ec73359_12445_1_374) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_922 q p (ec73359_12445_1_478 q p) ec73359_12445_1_242 ec73359_12445_1_504 ec73359_12445_1_374 (ec73359_12445_1_1072 q p)

private theorem ec73359_12445_1_1092 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_230 q p) ec73359_12445_1_372 → @Eq Real (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_526 ec73359_12445_1_372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_899 q p (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) ec73359_12445_1_526 ec73359_12445_1_372 (ec73359_12445_1_1075 q p)

private theorem ec73359_12445_1_1093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_253 q p)) ec73359_12445_1_537 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_244 q p) (ec73359_12445_1_253 q p))) (Nat.add ec73359_12445_1_526 ec73359_12445_1_537) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_904 q p (ec73359_12445_1_244 q p) (ec73359_12445_1_253 q p) ec73359_12445_1_526 ec73359_12445_1_537 (ec73359_12445_1_1075 q p)

private theorem ec73359_12445_1_1094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12445_1_312 (ec73359_12445_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_501 ec73359_12445_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_853 q p ec73359_12445_1_312 (ec73359_12445_1_41 q p) ec73359_12445_1_501 ec73359_12445_1_364 (ec73359_12445_1_845 q p ec73359_12445_1_280 ec73359_12445_1_312 (ec73359_12445_1_828 q p) (ec73359_12445_1_942 q p)) (ec73359_12445_1_1026 q p)

private theorem ec73359_12445_1_1095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_116 q (ec73359_12445_1_404 q p)) ec73359_12445_1_691 → @Eq Real (ec73359_12445_1_478 q p) (ec73359_12445_1_116 q (ec73359_12445_1_404 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_497 ec73359_12445_1_691) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_921 q p (ec73359_12445_1_478 q p) (ec73359_12445_1_116 q (ec73359_12445_1_404 q p)) ec73359_12445_1_497 ec73359_12445_1_691 (ec73359_12445_1_1071 q p)

private theorem ec73359_12445_1_1096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 3199)) ec73359_12445_1_631) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_631 Bool.false (nat_lit 3199) (ec73359_12445_1_1086 q p)

private theorem ec73359_12445_1_1097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_238 (ec73359_12445_1_791 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_238 (ec73359_12445_1_244 q p) (ec73359_12445_1_791 q p) (ec73359_12445_1_1070 q p)

private theorem ec73359_12445_1_1098 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_244 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_238) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_238 (ec73359_12445_1_244 q p) (ec73359_12445_1_791 q p) (ec73359_12445_1_1070 q p)

private theorem ec73359_12445_1_1099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_244 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_238) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_238 (ec73359_12445_1_244 q p) (ec73359_12445_1_791 q p) (ec73359_12445_1_1070 q p)

private theorem ec73359_12445_1_1100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_331 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_247) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_247 (ec73359_12445_1_331 q p) (ec73359_12445_1_795 q p) (ec73359_12445_1_1077 q p)

private theorem ec73359_12445_1_1101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_247 (ec73359_12445_1_795 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_247 (ec73359_12445_1_331 q p) (ec73359_12445_1_795 q p) (ec73359_12445_1_1077 q p)

private theorem ec73359_12445_1_1102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_331 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_247) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_247 (ec73359_12445_1_331 q p) (ec73359_12445_1_795 q p) (ec73359_12445_1_1077 q p)

private theorem ec73359_12445_1_1103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_201 ec73359_12445_1_287) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1057 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec73359_12445_1_411 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12445_1_296 q p)) (ec73359_12445_1_70 q p) (ec73359_12445_1_578 q p) (ec73359_12445_1_491 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec73359_12445_1_411 q p) (nat_lit 4) (ec73359_12445_1_296 q p) (ec73359_12445_1_573 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec73359_12445_1_461 q p (ec73359_12445_1_296 q p)) (ec73359_12445_1_573 q p) (ec73359_12445_1_600 q p) (ec73359_12445_1_884 q p) (ec73359_12445_1_884 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73359_12445_1_491 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12445_1_296 q p) (ec73359_12445_1_70 q p) Bool.false (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec73359_12445_1_70 q p) ec73359_12445_1_220 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec73359_12445_1_202 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))

private theorem ec73359_12445_1_1104 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_678 q p) ec73359_12445_1_527 → @Eq Real (ec73359_12445_1_678 q p) (ec73359_12445_1_116 q (ec73359_12445_1_648 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_707 ec73359_12445_1_527) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p (ec73359_12445_1_116 q (ec73359_12445_1_648 q p)) (ec73359_12445_1_678 q p) ec73359_12445_1_707 ec73359_12445_1_527 (ec73359_12445_1_1074 q p)

private theorem ec73359_12445_1_1105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_12445_1_58)) (Nat.mul (nat_lit 69) ec73359_12445_1_306) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_852 q p ec73359_12445_1_58 ec73359_12445_1_306 (nat_lit 69) (ec73359_12445_1_1087 q p)

private theorem ec73359_12445_1_1106 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12445_1_245 q p) (ec73359_12445_1_491 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_262 ec73359_12445_1_200) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_870 q p (ec73359_12445_1_245 q p) (ec73359_12445_1_491 q p) ec73359_12445_1_262 ec73359_12445_1_200 (ec73359_12445_1_869 q p (ec73359_12445_1_236 q p) ec73359_12445_1_254 (nat_lit 16) (ec73359_12445_1_864 q p ec73359_12445_1_90 (ec73359_12445_1_236 q p) (ec73359_12445_1_779 q p) (ec73359_12445_1_962 q p))) (ec73359_12445_1_975 q p)

private theorem ec73359_12445_1_1107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ (nat_lit 3)) ec73359_12445_1_417) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_867 q p ec73359_12445_1_417 Bool.false (nat_lit 3) (ec73359_12445_1_1103 q p)

private theorem ec73359_12445_1_1108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add (nat_lit 0) ec73359_12445_1_307) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_855 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 (nat_lit 0) ec73359_12445_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_842 q p)) (ec73359_12445_1_1088 q p)

private theorem ec73359_12445_1_1109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add (nat_lit 0) ec73359_12445_1_307) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1108 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec73359_12445_1_1110 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_251 q p) ec73359_12445_1_229) (Nat.add ec73359_12445_1_513 ec73359_12445_1_350) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12445_1_842 q p) (ec73359_12445_1_251 q p) ec73359_12445_1_229 ec73359_12445_1_513 ec73359_12445_1_350 (ec73359_12445_1_844 q p ec73359_12445_1_286 (ec73359_12445_1_251 q p) (ec73359_12445_1_835 q p) (ec73359_12445_1_841 q p)) (ec73359_12445_1_1063 q p)

private theorem ec73359_12445_1_1111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_240 ec73359_12445_1_346 → @LT.lt Real Real.instLT ec73359_12445_1_110 ec73359_12445_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_314 ec73359_12445_1_346) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_855 q p ec73359_12445_1_110 ec73359_12445_1_240 ec73359_12445_1_314 ec73359_12445_1_346 (ec73359_12445_1_1105 q p)

private theorem ec73359_12445_1_1112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_244 q p))) (Nat.mul (nat_lit 2) ec73359_12445_1_484) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_926 q p (ec73359_12445_1_244 q p) ec73359_12445_1_484 (nat_lit 2) (ec73359_12445_1_1099 q p)

private theorem ec73359_12445_1_1113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_261 q p) ec73359_12445_1_533 → @Eq Real (ec73359_12445_1_331 q p) (ec73359_12445_1_261 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_523 ec73359_12445_1_533) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_899 q p (ec73359_12445_1_331 q p) (ec73359_12445_1_261 q p) ec73359_12445_1_523 ec73359_12445_1_533 (ec73359_12445_1_1102 q p)

private theorem ec73359_12445_1_1114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_228) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_228 (ec73359_12445_1_424 q p) (ec73359_12445_1_767 q p) (ec73359_12445_1_1101 q p)

private theorem ec73359_12445_1_1115 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_424 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_228) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_228 (ec73359_12445_1_424 q p) (ec73359_12445_1_767 q p) (ec73359_12445_1_1101 q p)

private theorem ec73359_12445_1_1116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_228 (ec73359_12445_1_767 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_228 (ec73359_12445_1_424 q p) (ec73359_12445_1_767 q p) (ec73359_12445_1_1101 q p)

private theorem ec73359_12445_1_1117 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_331 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_215) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_215 (ec73359_12445_1_331 q p) (ec73359_12445_1_764 q p) (ec73359_12445_1_1097 q p)

private theorem ec73359_12445_1_1118 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_331 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_215) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_215 (ec73359_12445_1_331 q p) (ec73359_12445_1_764 q p) (ec73359_12445_1_1097 q p)

private theorem ec73359_12445_1_1119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_215 (ec73359_12445_1_764 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_215 (ec73359_12445_1_331 q p) (ec73359_12445_1_764 q p) (ec73359_12445_1_1097 q p)

private theorem ec73359_12445_1_1120 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec73359_12445_1_488 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec73359_12445_1_638 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_40 (nat_lit 0) (ec73359_12445_1_488 q p) (ec73359_12445_1_638 q p) (ec73359_12445_1_84 (ec73359_12445_1_630 q p) ec73359_12445_1_290 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_488 q p) (nat_lit 0) ec73359_12445_1_91 (ec73359_12445_1_651 q p) (ec73359_12445_1_827 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec73359_12445_1_709 q p Bool.true Bool.false (ec73359_12445_1_679 q p Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_649 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_320 q p) (nat_lit 0) ec73359_12445_1_132 (ec73359_12445_1_653 q p) (ec73359_12445_1_801 q p) (ec73359_12445_1_939 q p))) (ec73359_12445_1_933 q p))) (ec73359_12445_1_1031 q p)

private theorem ec73359_12445_1_1121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3664) ec73359_12445_1_187 (Nat.add (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec73359_12445_1_243) ec73359_12445_1_213)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) s → @LE.le Real Real.instLE (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_988 q p (ec73359_12445_1_869 q p (ec73359_12445_1_469 q p) ec73359_12445_1_243 (nat_lit 2) (ec73359_12445_1_864 q p ec73359_12445_1_35 (ec73359_12445_1_469 q p) (ec73359_12445_1_740 q p) (ec73359_12445_1_964 q p)))

private theorem ec73359_12445_1_1122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3664) ec73359_12445_1_187 (Nat.add (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) (Nat.mul (Nat.succ (nat_lit 15)) (Nat.add (Nat.mul (nat_lit 2) ec73359_12445_1_243) ec73359_12445_1_213)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) s → @LE.le Real Real.instLE (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1121 q p (nat_lit 15)

private theorem ec73359_12445_1_1123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) s → @LE.le Real Real.instLE (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1122 q p (@Eq.refl Bool Bool.true)

private theorem ec73359_12445_1_1124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)) (Nat.add ec73359_12445_1_780 ec73359_12445_1_734) Bool.true → @LE.le Real Real.instLE (ec73359_12445_1_670 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_469 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1123 q p Bool.true

private theorem ec73359_12445_1_1125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_501 ec73359_12445_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1094 q p (ec73359_12445_1_936 q p)

private theorem ec73359_12445_1_1126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 27116)) ec73359_12445_1_319) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_319 Bool.true (nat_lit 27116) (ec73359_12445_1_1109 q p)

private theorem ec73359_12445_1_1127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_251 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_225 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_516 ec73359_12445_1_317) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_849 q p (ec73359_12445_1_251 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_225 q p)) ec73359_12445_1_516 ec73359_12445_1_317 (ec73359_12445_1_845 q p ec73359_12445_1_286 (ec73359_12445_1_251 q p) (ec73359_12445_1_835 q p) (ec73359_12445_1_841 q p)) (ec73359_12445_1_1078 q p)

private theorem ec73359_12445_1_1128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_516 ec73359_12445_1_317) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1127 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12445_1_208 q p)).1

private theorem ec73359_12445_1_1129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) ec73359_12445_1_535 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_435 ec73359_12445_1_535) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_865 q p ec73359_12445_1_435 ec73359_12445_1_535 Bool.false Bool.false (ec73359_12445_1_1107 q p)

private theorem ec73359_12445_1_1130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_106 q p) (ec73359_12445_1_60 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_364 ec73359_12445_1_486) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1051 q p (ec73359_12445_1_844 q p ec73359_12445_1_264 (ec73359_12445_1_106 q p) (ec73359_12445_1_824 q p) (ec73359_12445_1_951 q p))

private theorem ec73359_12445_1_1131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_364 ec73359_12445_1_486) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1130 q p (ec73359_12445_1_56 q p)

private theorem ec73359_12445_1_1132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_12445_1_509 q p) (ec73359_12445_1_648 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_519 ec73359_12445_1_543) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1040 q p (ec73359_12445_1_913 q p ec73359_12445_1_304 (ec73359_12445_1_648 q p) (ec73359_12445_1_881 q p) (ec73359_12445_1_950 q p))

private theorem ec73359_12445_1_1133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 3199)) ec73359_12445_1_623) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_623 Bool.false (nat_lit 3199) (ec73359_12445_1_1125 q p)

private theorem ec73359_12445_1_1134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_713 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_282 ec73359_12445_1_358) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_866 q p (ec73359_12445_1_713 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p)) ec73359_12445_1_282 ec73359_12445_1_358 (ec73359_12445_1_864 q p ec73359_12445_1_179 (ec73359_12445_1_713 q p) (ec73359_12445_1_830 q p) (ec73359_12445_1_861 q p)) (ec73359_12445_1_1085 q p)

private theorem ec73359_12445_1_1135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_331 q p) ec73359_12445_1_475 → @Eq Real (ec73359_12445_1_331 q p) (ec73359_12445_1_261 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_499 ec73359_12445_1_475) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p (ec73359_12445_1_261 q p) (ec73359_12445_1_331 q p) ec73359_12445_1_499 ec73359_12445_1_475 (ec73359_12445_1_1112 q p)

private theorem ec73359_12445_1_1136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_604) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_604 Bool.false (nat_lit 799) (ec73359_12445_1_1128 q p)

private theorem ec73359_12445_1_1137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_106 q p)) ec73359_12445_1_541 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p))) (Nat.add ec73359_12445_1_511 ec73359_12445_1_541) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_904 q p (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p) ec73359_12445_1_511 ec73359_12445_1_541 (ec73359_12445_1_1115 q p)

private theorem ec73359_12445_1_1138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_210 ec73359_12445_1_25 (ec73359_12445_1_750 q p) (ec73359_12445_1_1116 q p)

private theorem ec73359_12445_1_1139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_210 (ec73359_12445_1_750 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_210 ec73359_12445_1_25 (ec73359_12445_1_750 q p) (ec73359_12445_1_1116 q p)

private theorem ec73359_12445_1_1140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_210 ec73359_12445_1_25 (ec73359_12445_1_750 q p) (ec73359_12445_1_1116 q p)

private theorem ec73359_12445_1_1141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_282 ec73359_12445_1_358) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p))

private theorem ec73359_12445_1_1142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_614) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_614 Bool.false (nat_lit 799) (ec73359_12445_1_1131 q p)

private theorem ec73359_12445_1_1143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_32) ec73359_12445_1_538 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_331 q p) ec73359_12445_1_32)) (Nat.add ec73359_12445_1_474 ec73359_12445_1_538) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_918 q p (ec73359_12445_1_331 q p) ec73359_12445_1_32 ec73359_12445_1_474 ec73359_12445_1_538 (ec73359_12445_1_1118 q p)

private theorem ec73359_12445_1_1144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_223 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_191) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_191 (ec73359_12445_1_223 q p) (ec73359_12445_1_732 q p) (ec73359_12445_1_1119 q p)

private theorem ec73359_12445_1_1145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_223 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_191) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_191 (ec73359_12445_1_223 q p) (ec73359_12445_1_732 q p) (ec73359_12445_1_1119 q p)

private theorem ec73359_12445_1_1146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_191 (ec73359_12445_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_191 (ec73359_12445_1_223 q p) (ec73359_12445_1_732 q p) (ec73359_12445_1_1119 q p)

private theorem ec73359_12445_1_1147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec73359_12445_1_549) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_867 q p ec73359_12445_1_549 Bool.false (nat_lit 15) (ec73359_12445_1_1141 q p)

private theorem ec73359_12445_1_1148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_805 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_634 ec73359_12445_1_805) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_634 ec73359_12445_1_805 Bool.false Bool.false (ec73359_12445_1_1133 q p)

private theorem ec73359_12445_1_1149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_628 ec73359_12445_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_628 ec73359_12445_1_572 Bool.false Bool.false (ec73359_12445_1_1142 q p)

private theorem ec73359_12445_1_1150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_25)) (Nat.mul (nat_lit 2) ec73359_12445_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_907 q p (nat_lit 2) (ec73359_12445_1_1138 q p)

private theorem ec73359_12445_1_1151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_25)) (Nat.mul (nat_lit 4) ec73359_12445_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_907 q p (nat_lit 4) (ec73359_12445_1_1138 q p)

private theorem ec73359_12445_1_1152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_192 (ec73359_12445_1_730 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_192 ec73359_12445_1_27 (ec73359_12445_1_730 q p) (ec73359_12445_1_1139 q p)

private theorem ec73359_12445_1_1153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_192 ec73359_12445_1_27 (ec73359_12445_1_730 q p) (ec73359_12445_1_1139 q p)

private theorem ec73359_12445_1_1154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_192 ec73359_12445_1_27 (ec73359_12445_1_730 q p) (ec73359_12445_1_1139 q p)

private theorem ec73359_12445_1_1155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_508 q p)) (ec73359_12445_1_302 ec73359_12445_1_250) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 800068) ec73359_12445_1_297 (Nat.add (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) (Nat.mul (Nat.succ n) (Nat.add (ec73359_12445_1_302 ec73359_12445_1_250) (Nat.add ec73359_12445_1_513 ec73359_12445_1_350))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_375 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) (ec73359_12445_1_375 q p) (ec73359_12445_1_508 q p) (Nat.add ec73359_12445_1_513 ec73359_12445_1_350) (ec73359_12445_1_302 ec73359_12445_1_250) (ec73359_12445_1_1110 q p)

private theorem ec73359_12445_1_1156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_253 q p) (ec73359_12445_1_232 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_349 ec73359_12445_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1067 q p (ec73359_12445_1_844 q p ec73359_12445_1_263 (ec73359_12445_1_253 q p) (ec73359_12445_1_820 q p) (ec73359_12445_1_954 q p))

private theorem ec73359_12445_1_1157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_349 ec73359_12445_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1156 q p (ec73359_12445_1_227 q p)

private theorem ec73359_12445_1_1158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_246 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_188) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_188 (ec73359_12445_1_246 q p) (ec73359_12445_1_704 q p) (ec73359_12445_1_1146 q p)

private theorem ec73359_12445_1_1159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_188 (ec73359_12445_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_188 (ec73359_12445_1_246 q p) (ec73359_12445_1_704 q p) (ec73359_12445_1_1146 q p)

private theorem ec73359_12445_1_1160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_246 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_188) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_188 (ec73359_12445_1_246 q p) (ec73359_12445_1_704 q p) (ec73359_12445_1_1146 q p)

private theorem ec73359_12445_1_1161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_508 q p) (ec73359_12445_1_479 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_647 ec73359_12445_1_465) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1058 q p (ec73359_12445_1_844 q p ec73359_12445_1_250 (ec73359_12445_1_508 q p) (ec73359_12445_1_803 q p) (ec73359_12445_1_961 q p))

private theorem ec73359_12445_1_1162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_603) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_603 Bool.false (nat_lit 799) (ec73359_12445_1_1157 q p)

private theorem ec73359_12445_1_1163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_29) ec73359_12445_1_466 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29)) (Nat.add ec73359_12445_1_514 ec73359_12445_1_466) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_904 q p ec73359_12445_1_57 ec73359_12445_1_29 ec73359_12445_1_514 ec73359_12445_1_466 (ec73359_12445_1_1151 q p)

private theorem ec73359_12445_1_1164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_31) ec73359_12445_1_472 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_72 ec73359_12445_1_31)) (Nat.add ec73359_12445_1_515 ec73359_12445_1_472) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_904 q p ec73359_12445_1_72 ec73359_12445_1_31 ec73359_12445_1_515 ec73359_12445_1_472 (ec73359_12445_1_1150 q p)

private theorem ec73359_12445_1_1165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_12445_1_27) (Nat.mul (nat_lit 256) ec73359_12445_1_485) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_895 q p ec73359_12445_1_27 ec73359_12445_1_485 (nat_lit 256) (ec73359_12445_1_1154 q p)

private theorem ec73359_12445_1_1166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_27)) (Nat.mul (nat_lit 2) ec73359_12445_1_480) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_906 q p (nat_lit 2) (ec73359_12445_1_1153 q p)

private theorem ec73359_12445_1_1167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_27)) (Nat.mul (nat_lit 4) ec73359_12445_1_480) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_906 q p (nat_lit 4) (ec73359_12445_1_1153 q p)

private theorem ec73359_12445_1_1168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_186) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_186 ec73359_12445_1_31 (ec73359_12445_1_717 q p) (ec73359_12445_1_1152 q p)

private theorem ec73359_12445_1_1169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_186 (ec73359_12445_1_717 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_186 ec73359_12445_1_31 (ec73359_12445_1_717 q p) (ec73359_12445_1_1152 q p)

private theorem ec73359_12445_1_1170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_186) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_186 ec73359_12445_1_31 (ec73359_12445_1_717 q p) (ec73359_12445_1_1152 q p)

private theorem ec73359_12445_1_1171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) ec73359_12445_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_183) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_183 ec73359_12445_1_27 (ec73359_12445_1_666 q p) (ec73359_12445_1_1159 q p)

private theorem ec73359_12445_1_1172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_183 (ec73359_12445_1_666 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_183 ec73359_12445_1_27 (ec73359_12445_1_666 q p) (ec73359_12445_1_1159 q p)

private theorem ec73359_12445_1_1173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_183) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_183 ec73359_12445_1_27 (ec73359_12445_1_666 q p) (ec73359_12445_1_1159 q p)

private theorem ec73359_12445_1_1174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_32 ec73359_12445_1_536 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_246 q p) ec73359_12445_1_32) (Nat.add ec73359_12445_1_449 ec73359_12445_1_536) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_922 q p (ec73359_12445_1_246 q p) ec73359_12445_1_32 ec73359_12445_1_449 ec73359_12445_1_536 (ec73359_12445_1_1158 q p)

private theorem ec73359_12445_1_1175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_223 q p)) ec73359_12445_1_468 → @Eq Real (ec73359_12445_1_246 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_223 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_455 ec73359_12445_1_468) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_921 q p (ec73359_12445_1_246 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_223 q p)) ec73359_12445_1_455 ec73359_12445_1_468 (ec73359_12445_1_1160 q p)

private theorem ec73359_12445_1_1176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29)) (Nat.add ec73359_12445_1_443 ec73359_12445_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1003 q p (ec73359_12445_1_1008 q p)

private theorem ec73359_12445_1_1177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_29 ec73359_12445_1_467 → @Eq Real ec73359_12445_1_29 ec73359_12445_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_496 ec73359_12445_1_467) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p ec73359_12445_1_68 ec73359_12445_1_29 ec73359_12445_1_496 ec73359_12445_1_467 (ec73359_12445_1_1167 q p)

private theorem ec73359_12445_1_1178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_31 ec73359_12445_1_473 → @Eq Real ec73359_12445_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_27) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_503 ec73359_12445_1_473) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_27) ec73359_12445_1_31 ec73359_12445_1_503 ec73359_12445_1_473 (ec73359_12445_1_1166 q p)

private theorem ec73359_12445_1_1179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_181 (ec73359_12445_1_699 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_181 ec73359_12445_1_29 (ec73359_12445_1_699 q p) (ec73359_12445_1_1169 q p)

private theorem ec73359_12445_1_1180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_181) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_181 ec73359_12445_1_29 (ec73359_12445_1_699 q p) (ec73359_12445_1_1169 q p)

private theorem ec73359_12445_1_1181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_181) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_181 ec73359_12445_1_29 (ec73359_12445_1_699 q p) (ec73359_12445_1_1169 q p)

private theorem ec73359_12445_1_1182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_842 q p) ec73359_12445_1_30 ec73359_12445_1_383 → @Eq Real ec73359_12445_1_30 ec73359_12445_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_602 ec73359_12445_1_383) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_848 q p ec73359_12445_1_147 ec73359_12445_1_30 ec73359_12445_1_602 ec73359_12445_1_383 (ec73359_12445_1_1176 q p)

private theorem ec73359_12445_1_1183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_29 ec73359_12445_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_434 ec73359_12445_1_397) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1013 q p (ec73359_12445_1_1009 q p)

private theorem ec73359_12445_1_1184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_434 ec73359_12445_1_397) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1183 q p ec73359_12445_1_107

private theorem ec73359_12445_1_1185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_27)) (Nat.mul (nat_lit 4) ec73359_12445_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_926 q p ec73359_12445_1_27 ec73359_12445_1_441 (nat_lit 4) (ec73359_12445_1_1173 q p)

private theorem ec73359_12445_1_1186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_12445_1_27) (Nat.mul (nat_lit 256) ec73359_12445_1_445) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_925 q p ec73359_12445_1_27 ec73359_12445_1_445 (nat_lit 256) (ec73359_12445_1_1171 q p)

private theorem ec73359_12445_1_1187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) ec73359_12445_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_170 ec73359_12445_1_25 (ec73359_12445_1_610 q p) (ec73359_12445_1_1172 q p)

private theorem ec73359_12445_1_1188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_170 (ec73359_12445_1_610 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_170 ec73359_12445_1_25 (ec73359_12445_1_610 q p) (ec73359_12445_1_1172 q p)

private theorem ec73359_12445_1_1189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_170 ec73359_12445_1_25 (ec73359_12445_1_610 q p) (ec73359_12445_1_1172 q p)

private theorem ec73359_12445_1_1190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_424 q p) (ec73359_12445_1_400 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_645 ec73359_12445_1_444) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1059 q p (ec73359_12445_1_844 q p ec73359_12445_1_214 (ec73359_12445_1_424 q p) (ec73359_12445_1_763 q p) (ec73359_12445_1_969 q p))

private theorem ec73359_12445_1_1191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_670 q p) (ec73359_12445_1_686 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_212 ec73359_12445_1_398) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_984 q p (ec73359_12445_1_1046 q p)

private theorem ec73359_12445_1_1192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 3199)) ec73359_12445_1_598) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_598 Bool.false (nat_lit 3199) (ec73359_12445_1_1184 q p)

private theorem ec73359_12445_1_1193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_166 (ec73359_12445_1_659 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_166 ec73359_12445_1_26 (ec73359_12445_1_659 q p) (ec73359_12445_1_1179 q p)

private theorem ec73359_12445_1_1194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_166 ec73359_12445_1_26 (ec73359_12445_1_659 q p) (ec73359_12445_1_1179 q p)

private theorem ec73359_12445_1_1195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_166 ec73359_12445_1_26 (ec73359_12445_1_659 q p) (ec73359_12445_1_1179 q p)

private theorem ec73359_12445_1_1196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_111 q) (ec73359_12445_1_404 q p)) (Nat.add ec73359_12445_1_532 ec73359_12445_1_510) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_992 q p (ec73359_12445_1_1041 q p)

private theorem ec73359_12445_1_1197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_323 ec73359_12445_1_448) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1089 q p (ec73359_12445_1_844 q p ec73359_12445_1_235 (ec73359_12445_1_244 q p) (ec73359_12445_1_793 q p) (ec73359_12445_1_965 q p))

private theorem ec73359_12445_1_1198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_323 ec73359_12445_1_448) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1197 q p (ec73359_12445_1_226 q p)

private theorem ec73359_12445_1_1199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_29 ec73359_12445_1_414 → @Eq Real ec73359_12445_1_29 ec73359_12445_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_456 ec73359_12445_1_414) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p ec73359_12445_1_68 ec73359_12445_1_29 ec73359_12445_1_456 ec73359_12445_1_414 (ec73359_12445_1_1185 q p)

private theorem ec73359_12445_1_1200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_25)) (Nat.mul (nat_lit 4) ec73359_12445_1_426) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_926 q p ec73359_12445_1_25 ec73359_12445_1_426 (nat_lit 4) (ec73359_12445_1_1189 q p)

private theorem ec73359_12445_1_1201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) ec73359_12445_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_157) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_157 ec73359_12445_1_29 (ec73359_12445_1_577 q p) (ec73359_12445_1_1188 q p)

private theorem ec73359_12445_1_1202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_157) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_157 ec73359_12445_1_29 (ec73359_12445_1_577 q p) (ec73359_12445_1_1188 q p)

private theorem ec73359_12445_1_1203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_157 (ec73359_12445_1_577 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_157 ec73359_12445_1_29 (ec73359_12445_1_577 q p) (ec73359_12445_1_1188 q p)

private theorem ec73359_12445_1_1204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_111 q) (ec73359_12445_1_331 q p)) (Nat.add ec73359_12445_1_558 ec73359_12445_1_521) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_903 q p (ec73359_12445_1_111 q) (ec73359_12445_1_331 q p) ec73359_12445_1_558 ec73359_12445_1_521 (ec73359_12445_1_892 q p ec73359_12445_1_318 (ec73359_12445_1_111 q) (ec73359_12445_1_876 q p) (ec73359_12445_1_957 q p)) (ec73359_12445_1_1100 q p)

private theorem ec73359_12445_1_1205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_786 q p) (Nat.add ec73359_12445_1_172 ec73359_12445_1_395) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_977 q p (ec73359_12445_1_1068 q p)

private theorem ec73359_12445_1_1206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_25 ec73359_12445_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_337 ec73359_12445_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1066 q p (ec73359_12445_1_981 q p)

private theorem ec73359_12445_1_1207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_337 ec73359_12445_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1206 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec73359_12445_1_1208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_470 ec73359_12445_1_289) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1045 q p (ec73359_12445_1_997 q p)

private theorem ec73359_12445_1_1209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_156) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_156 ec73359_12445_1_30 (ec73359_12445_1_616 q p) (ec73359_12445_1_1193 q p)

private theorem ec73359_12445_1_1210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_156 (ec73359_12445_1_616 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_156 ec73359_12445_1_30 (ec73359_12445_1_616 q p) (ec73359_12445_1_1193 q p)

private theorem ec73359_12445_1_1211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_156) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_156 ec73359_12445_1_30 (ec73359_12445_1_616 q p) (ec73359_12445_1_1193 q p)

private theorem ec73359_12445_1_1212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_588) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_588 Bool.false (nat_lit 799) (ec73359_12445_1_1198 q p)

private theorem ec73359_12445_1_1213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 12799)) ec73359_12445_1_585) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_585 Bool.false (nat_lit 12799) (ec73359_12445_1_1207 q p)

private theorem ec73359_12445_1_1214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_29) ec73359_12445_1_412 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29)) (Nat.add ec73359_12445_1_436 ec73359_12445_1_412) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_918 q p ec73359_12445_1_57 ec73359_12445_1_29 ec73359_12445_1_436 ec73359_12445_1_412 (ec73359_12445_1_1200 q p)

private theorem ec73359_12445_1_1215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_122 (ec73359_12445_1_546 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_122 ec73359_12445_1_30 (ec73359_12445_1_546 q p) (ec73359_12445_1_1203 q p)

private theorem ec73359_12445_1_1216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_122 ec73359_12445_1_30 (ec73359_12445_1_546 q p) (ec73359_12445_1_1203 q p)

private theorem ec73359_12445_1_1217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) ec73359_12445_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_122 ec73359_12445_1_30 (ec73359_12445_1_546 q p) (ec73359_12445_1_1203 q p)

private theorem ec73359_12445_1_1218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) ec73359_12445_1_589 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_582 ec73359_12445_1_589) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_865 q p ec73359_12445_1_582 ec73359_12445_1_589 Bool.true Bool.true (ec73359_12445_1_1208 q p)

private theorem ec73359_12445_1_1219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_611 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_594 ec73359_12445_1_611) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_594 ec73359_12445_1_611 Bool.false Bool.false (ec73359_12445_1_1212 q p)

private theorem ec73359_12445_1_1220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_41 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_136) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_136 (ec73359_12445_1_41 q p) (ec73359_12445_1_579 q p) (ec73359_12445_1_1210 q p)

private theorem ec73359_12445_1_1221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_136 (ec73359_12445_1_579 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_136 (ec73359_12445_1_41 q p) (ec73359_12445_1_579 q p) (ec73359_12445_1_1210 q p)

private theorem ec73359_12445_1_1222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_41 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_136) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_136 (ec73359_12445_1_41 q p) (ec73359_12445_1_579 q p) (ec73359_12445_1_1210 q p)

private theorem ec73359_12445_1_1223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_312 ec73359_12445_1_562 → @Eq Real ec73359_12445_1_312 ec73359_12445_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_442 ec73359_12445_1_562) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p ec73359_12445_1_30 ec73359_12445_1_312 ec73359_12445_1_442 ec73359_12445_1_562 (ec73359_12445_1_1209 q p)

private theorem ec73359_12445_1_1224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_647 ec73359_12445_1_465) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1161 q p (ec73359_12445_1_959 q p)

private theorem ec73359_12445_1_1225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_636 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_590 ec73359_12445_1_636) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_590 ec73359_12445_1_636 Bool.false Bool.false (ec73359_12445_1_1213 q p)

private theorem ec73359_12445_1_1226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_331 q p) ec73359_12445_1_32)) (Nat.add ec73359_12445_1_474 ec73359_12445_1_538) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1143 q p (ec73359_12445_1_911 q p ec73359_12445_1_294 ec73359_12445_1_32 (ec73359_12445_1_880 q p) (ec73359_12445_1_960 q p))

private theorem ec73359_12445_1_1227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_82 (ec73359_12445_1_490 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_82 (ec73359_12445_1_41 q p) (ec73359_12445_1_490 q p) (ec73359_12445_1_1215 q p)

private theorem ec73359_12445_1_1228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_41 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_82 (ec73359_12445_1_41 q p) (ec73359_12445_1_490 q p) (ec73359_12445_1_1215 q p)

private theorem ec73359_12445_1_1229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_41 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_82 (ec73359_12445_1_41 q p) (ec73359_12445_1_490 q p) (ec73359_12445_1_1215 q p)

private theorem ec73359_12445_1_1230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_645 ec73359_12445_1_444) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1190 q p (ec73359_12445_1_949 q p)

private theorem ec73359_12445_1_1231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_312 ec73359_12445_1_552 → @Eq Real ec73359_12445_1_312 ec73359_12445_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_403 ec73359_12445_1_552) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p ec73359_12445_1_30 ec73359_12445_1_312 ec73359_12445_1_403 ec73359_12445_1_552 (ec73359_12445_1_1216 q p)

private theorem ec73359_12445_1_1232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_212 ec73359_12445_1_398) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1191 q p (ec73359_12445_1_948 q p)

private theorem ec73359_12445_1_1233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12445_1_234 ec73359_12445_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_347 ec73359_12445_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1083 q p (ec73359_12445_1_1004 q p)

private theorem ec73359_12445_1_1234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_347 ec73359_12445_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1233 q p ec73359_12445_1_164

private theorem ec73359_12445_1_1235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_722) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_722 Bool.false (nat_lit 799) (ec73359_12445_1_1224 q p)

private theorem ec73359_12445_1_1236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_670 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73359_12445_1_89 (ec73359_12445_1_781 q p) (Nat.add ec73359_12445_1_172 ec73359_12445_1_395) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_670 q p) (nat_lit 0) ec73359_12445_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12445_1_786 q p)) (ec73359_12445_1_787 q p (nat_lit 1) (ec73359_12445_1_670 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_12445_1_932 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec73359_12445_1_1205 q p)

private theorem ec73359_12445_1_1237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_41 q p))) ec73359_12445_1_427 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_900 q p (ec73359_12445_1_41 q p) ec73359_12445_1_427 (ec73359_12445_1_1222 q p)

private theorem ec73359_12445_1_1238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_12445_1_41 q p))) (Nat.mul (nat_lit 60) ec73359_12445_1_430) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_905 q p (ec73359_12445_1_41 q p) ec73359_12445_1_430 (nat_lit 60) (ec73359_12445_1_1220 q p)

private theorem ec73359_12445_1_1239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec73359_12445_1_41 q p)) (Nat.mul (nat_lit 45) ec73359_12445_1_427) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_895 q p (ec73359_12445_1_41 q p) ec73359_12445_1_427 (nat_lit 45) (ec73359_12445_1_1222 q p)

private theorem ec73359_12445_1_1240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_221 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_94) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_94 (ec73359_12445_1_221 q p) (ec73359_12445_1_489 q p) (ec73359_12445_1_1221 q p)

private theorem ec73359_12445_1_1241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_94 (ec73359_12445_1_489 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_94 (ec73359_12445_1_221 q p) (ec73359_12445_1_489 q p) (ec73359_12445_1_1221 q p)

private theorem ec73359_12445_1_1242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_221 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_94) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_94 (ec73359_12445_1_221 q p) (ec73359_12445_1_489 q p) (ec73359_12445_1_1221 q p)

private theorem ec73359_12445_1_1243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12445_1_48 q) (ec73359_12445_1_638 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_48 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_638 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_12445_1_48 q) (ec73359_12445_1_638 q p)).2.2.2.2.2.2.2.2.2.2.1 (ec73359_12445_1_1236 q p)

private theorem ec73359_12445_1_1244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec73359_12445_1_670 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec73359_12445_1_469 q p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec73359_12445_1_670 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec73359_12445_1_469 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_40 (nat_lit 1) (ec73359_12445_1_670 q p) (ec73359_12445_1_469 q p) (ec73359_12445_1_1236 q p)

private theorem ec73359_12445_1_1245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 800068) ec73359_12445_1_297 (Nat.add (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) (Nat.mul (Nat.succ n) (Nat.add (ec73359_12445_1_302 ec73359_12445_1_250) (Nat.add ec73359_12445_1_513 ec73359_12445_1_350))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_375 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1155 q p (ec73359_12445_1_845 q p ec73359_12445_1_250 (ec73359_12445_1_508 q p) (ec73359_12445_1_803 q p) (ec73359_12445_1_961 q p))

private theorem ec73359_12445_1_1246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 800068) ec73359_12445_1_297 (Nat.add (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) (Nat.mul (Nat.succ (nat_lit 799)) (Nat.add (ec73359_12445_1_302 ec73359_12445_1_250) (Nat.add ec73359_12445_1_513 ec73359_12445_1_350))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_375 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1245 q p (nat_lit 799)

private theorem ec73359_12445_1_1247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_375 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1246 q p (@Eq.refl Bool Bool.true)

private theorem ec73359_12445_1_1248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_719) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_719 Bool.false (nat_lit 799) (ec73359_12445_1_1230 q p)

private theorem ec73359_12445_1_1249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec73359_12445_1_528) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_867 q p ec73359_12445_1_528 Bool.false (nat_lit 31) (ec73359_12445_1_1232 q p)

private theorem ec73359_12445_1_1250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 49)) ec73359_12445_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_587 Bool.false (nat_lit 49) (ec73359_12445_1_1234 q p)

private theorem ec73359_12445_1_1251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec73359_12445_1_41 q p))) (Nat.mul (nat_lit 5000) ec73359_12445_1_377) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_926 q p (ec73359_12445_1_41 q p) ec73359_12445_1_377 (nat_lit 5000) (ec73359_12445_1_1228 q p)

private theorem ec73359_12445_1_1252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_12445_1_41 q p)) (Nat.mul (nat_lit 60) ec73359_12445_1_386) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_925 q p (ec73359_12445_1_41 q p) ec73359_12445_1_386 (nat_lit 60) (ec73359_12445_1_1229 q p)

private theorem ec73359_12445_1_1253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_36 ec73359_12445_1_216 (ec73359_12445_1_313 q p) (ec73359_12445_1_1227 q p)

private theorem ec73359_12445_1_1254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) ec73359_12445_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_36 ec73359_12445_1_216 (ec73359_12445_1_313 q p) (ec73359_12445_1_1227 q p)

private theorem ec73359_12445_1_1255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_36 (ec73359_12445_1_313 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_36 ec73359_12445_1_216 (ec73359_12445_1_313 q p) (ec73359_12445_1_1227 q p)

private theorem ec73359_12445_1_1256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_678 q p) (ec73359_12445_1_116 q (ec73359_12445_1_648 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_707 ec73359_12445_1_527) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1104 q p (ec73359_12445_1_1000 q p)

private theorem ec73359_12445_1_1257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_221 q p) (ec73359_12445_1_92 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_345 ec73359_12445_1_385) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1056 q p (ec73359_12445_1_1034 q p)

private theorem ec73359_12445_1_1258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_345 ec73359_12445_1_385) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1257 q p (ec73359_12445_1_178 q p)

private theorem ec73359_12445_1_1259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_509 q p) ec73359_12445_1_522 → @Eq Real (ec73359_12445_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_331 q p) ec73359_12445_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_684 ec73359_12445_1_522) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_331 q p) ec73359_12445_1_32) (ec73359_12445_1_509 q p) ec73359_12445_1_684 ec73359_12445_1_522 (ec73359_12445_1_1226 q p)

private theorem ec73359_12445_1_1260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_52 ec73359_12445_1_216 (ec73359_12445_1_309 q p) (ec73359_12445_1_1241 q p)

private theorem ec73359_12445_1_1261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_52 (ec73359_12445_1_309 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_52 ec73359_12445_1_216 (ec73359_12445_1_309 q p) (ec73359_12445_1_1241 q p)

private theorem ec73359_12445_1_1262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_52 ec73359_12445_1_216 (ec73359_12445_1_309 q p) (ec73359_12445_1_1241 q p)

private theorem ec73359_12445_1_1263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_221 q p))) ec73359_12445_1_416 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_900 q p (ec73359_12445_1_221 q p) ec73359_12445_1_416 (ec73359_12445_1_1242 q p)

private theorem ec73359_12445_1_1264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_218 q p) ec73359_12445_1_382 → @Eq Real (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_440 ec73359_12445_1_382) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (ec73359_12445_1_75 q p) (ec73359_12445_1_218 q p) ec73359_12445_1_440 ec73359_12445_1_382 (ec73359_12445_1_1238 q p)

private theorem ec73359_12445_1_1265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_106 q p) ec73359_12445_1_540 → @Eq Real (ec73359_12445_1_106 q p) (ec73359_12445_1_60 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_427 ec73359_12445_1_540) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (ec73359_12445_1_60 q p) (ec73359_12445_1_106 q p) ec73359_12445_1_427 ec73359_12445_1_540 (ec73359_12445_1_1237 q p)

private theorem ec73359_12445_1_1266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_92 q p) ec73359_12445_1_437 → @Eq Real (ec73359_12445_1_221 q p) (ec73359_12445_1_92 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_413 ec73359_12445_1_437) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_899 q p (ec73359_12445_1_221 q p) (ec73359_12445_1_92 q p) ec73359_12445_1_413 ec73359_12445_1_437 (ec73359_12445_1_1240 q p)

private theorem ec73359_12445_1_1267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_593 ec73359_12445_1_333) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_593 ec73359_12445_1_333 Bool.false Bool.true (ec73359_12445_1_1250 q p)

private theorem ec73359_12445_1_1268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_723 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_721 ec73359_12445_1_723) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_721 ec73359_12445_1_723 Bool.false Bool.false (ec73359_12445_1_1248 q p)

private theorem ec73359_12445_1_1269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_576) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_576 Bool.false (nat_lit 799) (ec73359_12445_1_1258 q p)

private theorem ec73359_12445_1_1270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) ec73359_12445_1_18 ec73359_12445_1_144 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_916 q p ec73359_12445_1_18 (ec73359_12445_1_218 q p) ec73359_12445_1_144 (ec73359_12445_1_1255 q p)

private theorem ec73359_12445_1_1271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (ec73359_12445_1_218 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 ec73359_12445_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p ec73359_12445_1_18 (ec73359_12445_1_218 q p) ec73359_12445_1_144 (ec73359_12445_1_1255 q p)

private theorem ec73359_12445_1_1272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 ec73359_12445_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p ec73359_12445_1_18 (ec73359_12445_1_218 q p) ec73359_12445_1_144 (ec73359_12445_1_1255 q p)

private theorem ec73359_12445_1_1273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_12445_1_216) (Nat.mul (nat_lit 100) ec73359_12445_1_361) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_929 q p (nat_lit 100) (ec73359_12445_1_1254 q p)

private theorem ec73359_12445_1_1274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec73359_12445_1_216) (Nat.mul (nat_lit 1) ec73359_12445_1_361) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_929 q p (nat_lit 1) (ec73359_12445_1_1254 q p)

private theorem ec73359_12445_1_1275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_12445_1_216)) (Nat.mul (nat_lit 594) ec73359_12445_1_360) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_926 q p ec73359_12445_1_216 ec73359_12445_1_360 (nat_lit 594) (ec73359_12445_1_1253 q p)

private theorem ec73359_12445_1_1276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_25 ec73359_12445_1_428 → @Eq Real ec73359_12445_1_25 ec73359_12445_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_360 ec73359_12445_1_428) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p ec73359_12445_1_216 ec73359_12445_1_25 ec73359_12445_1_360 ec73359_12445_1_428 (ec73359_12445_1_1253 q p)

private theorem ec73359_12445_1_1277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_223 q p) ec73359_12445_1_464 → @Eq Real (ec73359_12445_1_223 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec73359_12445_1_41 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_399 ec73359_12445_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec73359_12445_1_41 q p)) (ec73359_12445_1_223 q p) ec73359_12445_1_399 ec73359_12445_1_464 (ec73359_12445_1_1251 q p)

private theorem ec73359_12445_1_1278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_246 q p) ec73359_12445_1_32) (Nat.add ec73359_12445_1_449 ec73359_12445_1_536) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1174 q p (ec73359_12445_1_913 q p ec73359_12445_1_294 ec73359_12445_1_32 (ec73359_12445_1_880 q p) (ec73359_12445_1_960 q p))

private theorem ec73359_12445_1_1279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (ec73359_12445_1_218 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 ec73359_12445_1_9) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p ec73359_12445_1_9 (ec73359_12445_1_218 q p) ec73359_12445_1_141 (ec73359_12445_1_1261 q p)

private theorem ec73359_12445_1_1280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) ec73359_12445_1_9 ec73359_12445_1_141 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_891 q p ec73359_12445_1_9 (ec73359_12445_1_218 q p) ec73359_12445_1_141 (ec73359_12445_1_1261 q p)

private theorem ec73359_12445_1_1281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 ec73359_12445_1_9) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p ec73359_12445_1_9 (ec73359_12445_1_218 q p) ec73359_12445_1_141 (ec73359_12445_1_1261 q p)

private theorem ec73359_12445_1_1282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_12445_1_216) (Nat.mul (nat_lit 100) ec73359_12445_1_394) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_908 q p (nat_lit 100) (ec73359_12445_1_1260 q p)

private theorem ec73359_12445_1_1283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec73359_12445_1_216) (Nat.mul (nat_lit 8) ec73359_12445_1_394) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_908 q p (nat_lit 8) (ec73359_12445_1_1260 q p)

private theorem ec73359_12445_1_1284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_12445_1_216)) (Nat.mul (nat_lit 594) ec73359_12445_1_401) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_905 q p ec73359_12445_1_216 ec73359_12445_1_401 (nat_lit 594) (ec73359_12445_1_1262 q p)

private theorem ec73359_12445_1_1285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_25 ec73359_12445_1_493 → @Eq Real ec73359_12445_1_25 ec73359_12445_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_401 ec73359_12445_1_493) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p ec73359_12445_1_216 ec73359_12445_1_25 ec73359_12445_1_401 ec73359_12445_1_493 (ec73359_12445_1_1262 q p)

private theorem ec73359_12445_1_1286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_253 q p) ec73359_12445_1_539 → @Eq Real (ec73359_12445_1_253 q p) (ec73359_12445_1_232 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_416 ec73359_12445_1_539) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (ec73359_12445_1_232 q p) (ec73359_12445_1_253 q p) ec73359_12445_1_416 ec73359_12445_1_539 (ec73359_12445_1_1263 q p)

private theorem ec73359_12445_1_1287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_324 ec73359_12445_1_379) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1082 q p (ec73359_12445_1_1035 q p)

private theorem ec73359_12445_1_1288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_324 ec73359_12445_1_379) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1287 q p (ec73359_12445_1_177 q p)

private theorem ec73359_12445_1_1289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_244 q p) (ec73359_12445_1_253 q p))) (Nat.add ec73359_12445_1_526 ec73359_12445_1_537) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1093 q p (ec73359_12445_1_1023 q p)

private theorem ec73359_12445_1_1290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_312 ec73359_12445_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_403 ec73359_12445_1_552) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1231 q p (ec73359_12445_1_913 q p ec73359_12445_1_315 ec73359_12445_1_312 (ec73359_12445_1_889 q p) (ec73359_12445_1_915 q p))

private theorem ec73359_12445_1_1291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_911 q p (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 134581148)) (ec73359_12445_1_1270 q p)

private theorem ec73359_12445_1_1292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)) ec73359_12445_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_913 q p (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 134581148)) (ec73359_12445_1_1270 q p)

private theorem ec73359_12445_1_1293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_403 ec73359_12445_1_552) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1290 q p ec73359_12445_1_518

private theorem ec73359_12445_1_1294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_12445_1_281 q) (ec73359_12445_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_566 ec73359_12445_1_427) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_897 q p (ec73359_12445_1_281 q) (ec73359_12445_1_41 q p) ec73359_12445_1_566 ec73359_12445_1_427 (ec73359_12445_1_890 q p ec73359_12445_1_335 (ec73359_12445_1_281 q) (ec73359_12445_1_883 q p) (ec73359_12445_1_893 q p)) (ec73359_12445_1_1222 q p)

private theorem ec73359_12445_1_1295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_225 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 110) (ec73359_12445_1_41 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_380 ec73359_12445_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1050 q p (ec73359_12445_1_1079 q p)

private theorem ec73359_12445_1_1296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_218 q p))) ec73359_12445_1_351 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_12445_1_912 q p) (ec73359_12445_1_218 q p) ec73359_12445_1_351 (ec73359_12445_1_1271 q p)

private theorem ec73359_12445_1_1297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_380 ec73359_12445_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1295 q p (ec73359_12445_1_39 q p ec73359_12445_1_55 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec73359_12445_1_1298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_75 q p) ec73359_12445_1_402 → @Eq Real (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_352 ec73359_12445_1_402) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_921 q p (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) ec73359_12445_1_352 ec73359_12445_1_402 (ec73359_12445_1_1272 q p)

private theorem ec73359_12445_1_1299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12445_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_890 q p (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 895423771068)) (ec73359_12445_1_1280 q p)

private theorem ec73359_12445_1_1300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) ec73359_12445_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_892 q p (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 895423771068)) (ec73359_12445_1_1280 q p)

private theorem ec73359_12445_1_1301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_571) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_571 Bool.false (nat_lit 799) (ec73359_12445_1_1288 q p)

private theorem ec73359_12445_1_1302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_63 ec73359_12445_1_460 → @LE.le Real Real.instLE ec73359_12445_1_234 ec73359_12445_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_384 ec73359_12445_1_460) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_917 q p ec73359_12445_1_234 ec73359_12445_1_63 ec73359_12445_1_384 ec73359_12445_1_460 (ec73359_12445_1_1275 q p)

private theorem ec73359_12445_1_1303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_63 ec73359_12445_1_505 → @LE.le Real Real.instLE ec73359_12445_1_234 ec73359_12445_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_408 ec73359_12445_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_897 q p ec73359_12445_1_234 ec73359_12445_1_63 ec73359_12445_1_408 ec73359_12445_1_505 (ec73359_12445_1_1284 q p)

private theorem ec73359_12445_1_1304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p))) (Nat.add ec73359_12445_1_511 ec73359_12445_1_541) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1137 q p (ec73359_12445_1_1011 q p)

private theorem ec73359_12445_1_1305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_312 ec73359_12445_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_442 ec73359_12445_1_562) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1223 q p (ec73359_12445_1_892 q p ec73359_12445_1_322 ec73359_12445_1_312 (ec73359_12445_1_879 q p) (ec73359_12445_1_946 q p))

private theorem ec73359_12445_1_1306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_424 q p) ec73359_12445_1_512 → @Eq Real (ec73359_12445_1_424 q p) (ec73359_12445_1_400 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_702 ec73359_12445_1_512) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (ec73359_12445_1_400 q p) (ec73359_12445_1_424 q p) ec73359_12445_1_702 ec73359_12445_1_512 (ec73359_12445_1_1289 q p)

private theorem ec73359_12445_1_1307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 799)) ec73359_12445_1_570) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_570 Bool.false (nat_lit 799) (ec73359_12445_1_1297 q p)

private theorem ec73359_12445_1_1308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_442 ec73359_12445_1_562) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1305 q p ec73359_12445_1_518

private theorem ec73359_12445_1_1309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_584 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_574 ec73359_12445_1_584) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_574 ec73359_12445_1_584 Bool.false Bool.false (ec73359_12445_1_1301 q p)

private theorem ec73359_12445_1_1310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12445_1_312 (ec73359_12445_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_550 ec73359_12445_1_386) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_917 q p ec73359_12445_1_312 (ec73359_12445_1_41 q p) ec73359_12445_1_550 ec73359_12445_1_386 (ec73359_12445_1_911 q p ec73359_12445_1_315 ec73359_12445_1_312 (ec73359_12445_1_889 q p) (ec73359_12445_1_915 q p)) (ec73359_12445_1_1229 q p)

private theorem ec73359_12445_1_1311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_12445_1_58)) (Nat.mul (nat_lit 69) ec73359_12445_1_339) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_926 q p ec73359_12445_1_58 ec73359_12445_1_339 (nat_lit 69) (ec73359_12445_1_1291 q p)

private theorem ec73359_12445_1_1312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73359_12445_1_58) (Nat.mul (nat_lit 1048576) ec73359_12445_1_362) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_895 q p ec73359_12445_1_58 ec73359_12445_1_362 (nat_lit 1048576) (ec73359_12445_1_1300 q p)

private theorem ec73359_12445_1_1313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_12445_1_58)) (Nat.mul (nat_lit 69) ec73359_12445_1_357) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_905 q p ec73359_12445_1_58 ec73359_12445_1_357 (nat_lit 69) (ec73359_12445_1_1299 q p)

private theorem ec73359_12445_1_1314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 975999)) ec73359_12445_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_669 Bool.false (nat_lit 975999) (ec73359_12445_1_1293 q p)

private theorem ec73359_12445_1_1315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (ec73359_12445_1_244 q p) ec73359_12445_1_481 → @Eq Real (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_351 ec73359_12445_1_481) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p (ec73359_12445_1_230 q p) (ec73359_12445_1_244 q p) ec73359_12445_1_351 ec73359_12445_1_481 (ec73359_12445_1_1296 q p)

private theorem ec73359_12445_1_1316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12445_1_312 (ec73359_12445_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_561 ec73359_12445_1_427) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_897 q p ec73359_12445_1_312 (ec73359_12445_1_41 q p) ec73359_12445_1_561 ec73359_12445_1_427 (ec73359_12445_1_890 q p ec73359_12445_1_322 ec73359_12445_1_312 (ec73359_12445_1_879 q p) (ec73359_12445_1_946 q p)) (ec73359_12445_1_1222 q p)

private theorem ec73359_12445_1_1317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_508 q p) ec73359_12445_1_531 → @Eq Real (ec73359_12445_1_508 q p) (ec73359_12445_1_479 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_700 ec73359_12445_1_531) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (ec73359_12445_1_479 q p) (ec73359_12445_1_508 q p) ec73359_12445_1_700 ec73359_12445_1_531 (ec73359_12445_1_1304 q p)

private theorem ec73359_12445_1_1318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 5872019199)) ec73359_12445_1_689) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_689 Bool.false (nat_lit 5872019199) (ec73359_12445_1_1308 q p)

private theorem ec73359_12445_1_1319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add (nat_lit 0) ec73359_12445_1_362) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_896 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 (nat_lit 0) ec73359_12445_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_894 q p)) (ec73359_12445_1_1300 q p)

private theorem ec73359_12445_1_1320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add (nat_lit 0) ec73359_12445_1_362) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1319 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec73359_12445_1_1321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add (nat_lit 0) ec73359_12445_1_336) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_919 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12445_1_58 (nat_lit 0) ec73359_12445_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_912 q p)) (ec73359_12445_1_1292 q p)

private theorem ec73359_12445_1_1322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add (nat_lit 0) ec73359_12445_1_336) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1321 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec73359_12445_1_1323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_240 ec73359_12445_1_418 → @LT.lt Real Real.instLT ec73359_12445_1_110 ec73359_12445_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_371 ec73359_12445_1_418) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_896 q p ec73359_12445_1_110 ec73359_12445_1_240 ec73359_12445_1_371 ec73359_12445_1_418 (ec73359_12445_1_1313 q p)

private theorem ec73359_12445_1_1324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_240 ec73359_12445_1_378 → @LT.lt Real Real.instLT ec73359_12445_1_110 ec73359_12445_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_353 ec73359_12445_1_378) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_919 q p ec73359_12445_1_110 ec73359_12445_1_240 ec73359_12445_1_353 ec73359_12445_1_378 (ec73359_12445_1_1311 q p)

private theorem ec73359_12445_1_1325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_566 ec73359_12445_1_427) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1294 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec73359_12445_1_272 q) (ec73359_12445_1_6 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_bound q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q) (Nat.add ec73359_12445_1_163 ec73359_12445_1_199) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_272 q) (nat_lit 0) (ec73359_12445_1_71 ec73359_12445_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12445_1_389 q)) (ec73359_12445_1_392 q ec73359_12445_1_7 (ec73359_12445_1_272 q) (ec73359_12445_1_115 q) (ec73359_12445_1_396 q)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12445_1_389 q) ec73359_12445_1_163 ec73359_12445_1_199 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12445_1_389 q) ec73359_12445_1_121 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12445_1_389 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12445_1_28 q) (nat_lit 0) ec73359_12445_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12445_1_389 q)) (ec73359_12445_1_388 q (nat_lit 1) (ec73359_12445_1_28 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec73359_12445_1_688 q)) (ec73359_12445_1_927 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12445_1_389 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec73359_12445_1_28 q)) (ec73359_12445_1_272 q) ec73359_12445_1_119 ec73359_12445_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12445_1_389 q) (ec73359_12445_1_28 q) ec73359_12445_1_83 (nat_lit 100) (ec73359_12445_1_392 q (nat_lit 1) (ec73359_12445_1_28 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec73359_12445_1_688 q))) (ec73359_12445_1_388 q ec73359_12445_1_7 (ec73359_12445_1_272 q) (ec73359_12445_1_115 q) (ec73359_12445_1_396 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12445_1_272 q) (ec73359_12445_1_28 q) Bool.false (nat_lit 100) (nat_lit 0) (ec73359_12445_1_269 q))))))

private theorem ec73359_12445_1_1326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_680 ec73359_12445_1_714) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_680 ec73359_12445_1_714 Bool.false Bool.false (ec73359_12445_1_1314 q p)

private theorem ec73359_12445_1_1327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_550 ec73359_12445_1_386) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1310 q p (ec73359_12445_1_936 q p)

private theorem ec73359_12445_1_1328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec73359_12445_1_110 ec73359_12445_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_314 ec73359_12445_1_346) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1111 q p (ec73359_12445_1_1064 q p)

private theorem ec73359_12445_1_1329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_314 ec73359_12445_1_346) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1328 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec73359_12445_1_1330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 44785438066)) ec73359_12445_1_370) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_370 Bool.true (nat_lit 44785438066) (ec73359_12445_1_1320 q p)

private theorem ec73359_12445_1_1331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 8943986)) ec73359_12445_1_348) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_348 Bool.true (nat_lit 8943986) (ec73359_12445_1_1322 q p)

private theorem ec73359_12445_1_1332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_561 ec73359_12445_1_427) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1316 q p (ec73359_12445_1_936 q p)

private theorem ec73359_12445_1_1333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_12445_1_690) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_690 Bool.false (nat_lit 6399) (ec73359_12445_1_1325 q p)

private theorem ec73359_12445_1_1334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 392)) ec73359_12445_1_557) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_557 Bool.true (nat_lit 392) (ec73359_12445_1_1329 q p)

private theorem ec73359_12445_1_1335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 975999)) ec73359_12445_1_663) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_663 Bool.false (nat_lit 975999) (ec73359_12445_1_1327 q p)

private theorem ec73359_12445_1_1336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_423 q p) (ec73359_12445_1_116 q (ec73359_12445_1_331 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_554 ec73359_12445_1_708) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_978 q p (ec73359_12445_1_1204 q p)

private theorem ec73359_12445_1_1337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 5872019199)) ec73359_12445_1_687) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_687 Bool.false (nat_lit 5872019199) (ec73359_12445_1_1332 q p)

private theorem ec73359_12445_1_1338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_563 ec73359_12445_1_613) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_563 ec73359_12445_1_613 Bool.true Bool.false (ec73359_12445_1_1334 q p)

private theorem ec73359_12445_1_1339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_405 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_698 ec73359_12445_1_405) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_698 ec73359_12445_1_405 Bool.false Bool.true (ec73359_12445_1_1333 q p)

private theorem ec73359_12445_1_1340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_59 q) ec73359_12445_1_26)) (Nat.add ec73359_12445_1_548 ec73359_12445_1_447) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1002 q p (ec73359_12445_1_1194 q p)

private theorem ec73359_12445_1_1341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_331 q p) (ec73359_12445_1_261 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_523 ec73359_12445_1_533) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1113 q p (ec73359_12445_1_1090 q p)

private theorem ec73359_12445_1_1342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_523 ec73359_12445_1_533) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1341 q p (ec73359_12445_1_291 q p)

private theorem ec73359_12445_1_1343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_30 ec73359_12445_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_602 ec73359_12445_1_383) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1182 q p (ec73359_12445_1_1016 q p)

private theorem ec73359_12445_1_1344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_602 ec73359_12445_1_383) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1343 q p ec73359_12445_1_159

private theorem ec73359_12445_1_1345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_369 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_673 ec73359_12445_1_369) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_673 ec73359_12445_1_369 Bool.false Bool.true (ec73359_12445_1_1335 q p)

private theorem ec73359_12445_1_1346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.mul (Nat.succ (nat_lit 3199)) ec73359_12445_1_710) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_850 q p ec73359_12445_1_710 Bool.false (nat_lit 3199) (ec73359_12445_1_1344 q p)

private theorem ec73359_12445_1_1347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_693) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_693 Bool.false (nat_lit 419430399) (ec73359_12445_1_1342 q p)

private theorem ec73359_12445_1_1348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (ec73359_12445_1_281 q) ec73359_12445_1_569 → @Eq Real (ec73359_12445_1_281 q) (ec73359_12445_1_97 q ec73359_12445_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_685 ec73359_12445_1_569) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (ec73359_12445_1_97 q ec73359_12445_1_26) (ec73359_12445_1_281 q) ec73359_12445_1_685 ec73359_12445_1_569 (ec73359_12445_1_1340 q p)

private theorem ec73359_12445_1_1349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_819 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_692 ec73359_12445_1_819) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_692 ec73359_12445_1_819 Bool.false Bool.true (ec73359_12445_1_1337 q p)

private theorem ec73359_12445_1_1350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_605 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_711 ec73359_12445_1_605) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_711 ec73359_12445_1_605 Bool.false Bool.false (ec73359_12445_1_1346 q p)

private theorem ec73359_12445_1_1351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_696 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_701 ec73359_12445_1_696) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_701 ec73359_12445_1_696 Bool.false Bool.false (ec73359_12445_1_1347 q p)

private theorem ec73359_12445_1_1352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_519 ec73359_12445_1_543) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1132 q p (ec73359_12445_1_1120 q p)

private theorem ec73359_12445_1_1353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_331 q p) (ec73359_12445_1_261 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_499 ec73359_12445_1_475) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1135 q p (ec73359_12445_1_1117 q p)

private theorem ec73359_12445_1_1354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_499 ec73359_12445_1_475) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1353 q p (ec73359_12445_1_291 q p)

private theorem ec73359_12445_1_1355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_554 ec73359_12445_1_708) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1336 q p ((ec73359_12445_1_367 q p).2.2.2.2.2.2.2.2.2.2.1 (ec73359_12445_1_953 q p))

private theorem ec73359_12445_1_1356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_423 q p) ec73359_12445_1_231) (Nat.add ec73359_12445_1_555 ec73359_12445_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_903 q p (ec73359_12445_1_423 q p) ec73359_12445_1_231 ec73359_12445_1_555 ec73359_12445_1_407 (ec73359_12445_1_892 q p ec73359_12445_1_308 (ec73359_12445_1_423 q p) (ec73359_12445_1_839 q p) (ec73359_12445_1_963 q p)) (ec73359_12445_1_1283 q p)

private theorem ec73359_12445_1_1357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_703) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_703 Bool.false (nat_lit 199) (ec73359_12445_1_1352 q p)

private theorem ec73359_12445_1_1358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_662 Bool.false (nat_lit 199) (ec73359_12445_1_1354 q p)

private theorem ec73359_12445_1_1359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_281 q) (ec73359_12445_1_97 q ec73359_12445_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_685 ec73359_12445_1_569) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1348 q p (ec73359_12445_1_892 q p ec73359_12445_1_335 (ec73359_12445_1_281 q) (ec73359_12445_1_883 q p) (ec73359_12445_1_893 q p))

private theorem ec73359_12445_1_1360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_765) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_765 Bool.false (nat_lit 419430399) (ec73359_12445_1_1355 q p)

private theorem ec73359_12445_1_1361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_106 q p) (ec73359_12445_1_60 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_427 ec73359_12445_1_540) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1265 q p (ec73359_12445_1_1010 q p)

private theorem ec73359_12445_1_1362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_427 ec73359_12445_1_540) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1361 q p (ec73359_12445_1_56 q p)

private theorem ec73359_12445_1_1363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_685 ec73359_12445_1_569) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1359 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_12445_1_272 q) (ec73359_12445_1_28 q) Bool.false (nat_lit 100) (nat_lit 1) (ec73359_12445_1_269 q) (@Eq.refl Bool Bool.true)).1 (ec73359_12445_1_927 q p))

private theorem ec73359_12445_1_1364 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_706 ec73359_12445_1_731) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_706 ec73359_12445_1_731 Bool.false Bool.false (ec73359_12445_1_1357 q p)

private theorem ec73359_12445_1_1365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_629 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_674 ec73359_12445_1_629) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_674 ec73359_12445_1_629 Bool.false Bool.false (ec73359_12445_1_1358 q p)

private theorem ec73359_12445_1_1366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_509 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_331 q p) ec73359_12445_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_684 ec73359_12445_1_522) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1259 q p (ec73359_12445_1_1021 q p)

private theorem ec73359_12445_1_1367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_677) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_677 Bool.false (nat_lit 419430399) (ec73359_12445_1_1362 q p)

private theorem ec73359_12445_1_1368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_478 q p) (ec73359_12445_1_116 q (ec73359_12445_1_404 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_497 ec73359_12445_1_691) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1095 q p (ec73359_12445_1_1196 q p)

private theorem ec73359_12445_1_1369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_12445_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_760 Bool.false (nat_lit 6399) (ec73359_12445_1_1363 q p)

private theorem ec73359_12445_1_1370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_246 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_223 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_455 ec73359_12445_1_468) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1175 q p (ec73359_12445_1_1144 q p)

private theorem ec73359_12445_1_1371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_455 ec73359_12445_1_468) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1370 q p (ec73359_12445_1_224 q p).1

private theorem ec73359_12445_1_1372 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_683 ec73359_12445_1_756) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_683 ec73359_12445_1_756 Bool.false Bool.false (ec73359_12445_1_1367 q p)

private theorem ec73359_12445_1_1373 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_59 q) ec73359_12445_1_103) (Nat.add ec73359_12445_1_551 ec73359_12445_1_376) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1001 q p (ec73359_12445_1_1312 q p)

private theorem ec73359_12445_1_1374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_253 q p) (ec73359_12445_1_232 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_416 ec73359_12445_1_539) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1286 q p (ec73359_12445_1_1024 q p)

private theorem ec73359_12445_1_1375 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_416 ec73359_12445_1_539) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1374 q p (ec73359_12445_1_227 q p)

private theorem ec73359_12445_1_1376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_684 ec73359_12445_1_522) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1366 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_12445_1_488 q p) (ec73359_12445_1_320 q p) Bool.false (nat_lit 16) (nat_lit 1) (ec73359_12445_1_487 q p) (@Eq.refl Bool Bool.true)).1 (ec73359_12445_1_939 q p))

private theorem ec73359_12445_1_1377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_639) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_639 Bool.false (nat_lit 199) (ec73359_12445_1_1371 q p)

private theorem ec73359_12445_1_1378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_508 q p)) (ec73359_12445_1_355 ec73359_12445_1_268) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 895423771068) ec73359_12445_1_354 (Nat.add (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) (Nat.mul (Nat.succ n) (Nat.add (ec73359_12445_1_355 ec73359_12445_1_268) (Nat.add ec73359_12445_1_555 ec73359_12445_1_407))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_542 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) (ec73359_12445_1_542 q p) (ec73359_12445_1_508 q p) (Nat.add ec73359_12445_1_555 ec73359_12445_1_407) (ec73359_12445_1_355 ec73359_12445_1_268) (ec73359_12445_1_1356 q p)

private theorem ec73359_12445_1_1379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_590 ec73359_12445_1_636) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1225 q p (ec73359_12445_1_1096 q p)

private theorem ec73359_12445_1_1380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_665) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_665 Bool.false (nat_lit 419430399) (ec73359_12445_1_1375 q p)

private theorem ec73359_12445_1_1381 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_72 ec73359_12445_1_31)) (Nat.add ec73359_12445_1_515 ec73359_12445_1_472) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1164 q p (ec73359_12445_1_1168 q p)

private theorem ec73359_12445_1_1382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_745) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_745 Bool.false (nat_lit 199) (ec73359_12445_1_1376 q p)

private theorem ec73359_12445_1_1383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_654 ec73359_12445_1_768) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_654 ec73359_12445_1_768 Bool.false Bool.false (ec73359_12445_1_1377 q p)

private theorem ec73359_12445_1_1384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29)) (Nat.add ec73359_12445_1_514 ec73359_12445_1_466) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1163 q p (ec73359_12445_1_1181 q p)

private theorem ec73359_12445_1_1385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_26 ec73359_12445_1_453 → @Eq Real ec73359_12445_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_72 ec73359_12445_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_671 ec73359_12445_1_453) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_72 ec73359_12445_1_31) ec73359_12445_1_26 ec73359_12445_1_671 ec73359_12445_1_453 (ec73359_12445_1_1381 q p)

private theorem ec73359_12445_1_1386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_27) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_503 ec73359_12445_1_473) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1178 q p (ec73359_12445_1_1170 q p)

private theorem ec73359_12445_1_1387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_503 ec73359_12445_1_473) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1386 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec73359_12445_1_1388 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_404 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_246 q p) ec73359_12445_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_517 ec73359_12445_1_681) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1069 q p (ec73359_12445_1_1278 q p)

private theorem ec73359_12445_1_1389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_12445_1_660) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_660 Bool.false (nat_lit 6399) (ec73359_12445_1_1387 q p)

private theorem ec73359_12445_1_1390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_894 q p) ec73359_12445_1_30 ec73359_12445_1_438 → @Eq Real ec73359_12445_1_30 ec73359_12445_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_661 ec73359_12445_1_438) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_898 q p ec73359_12445_1_147 ec73359_12445_1_30 ec73359_12445_1_661 ec73359_12445_1_438 (ec73359_12445_1_1384 q p)

private theorem ec73359_12445_1_1391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_29 ec73359_12445_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_496 ec73359_12445_1_467) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1177 q p (ec73359_12445_1_1180 q p)

private theorem ec73359_12445_1_1392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_496 ec73359_12445_1_467) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1391 q p ec73359_12445_1_107

private theorem ec73359_12445_1_1393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_478 q p) ec73359_12445_1_242) (Nat.add ec73359_12445_1_504 ec73359_12445_1_374) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1091 q p (ec73359_12445_1_1274 q p)

private theorem ec73359_12445_1_1394 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_526 ec73359_12445_1_372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1092 q p (ec73359_12445_1_1281 q p)

private theorem ec73359_12445_1_1395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_526 ec73359_12445_1_372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1394 q p (ec73359_12445_1_226 q p)

private theorem ec73359_12445_1_1396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_517 ec73359_12445_1_681) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1388 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_12445_1_373 q p) (ec73359_12445_1_237 q p) Bool.false (nat_lit 16) (nat_lit 1) (ec73359_12445_1_366 q p) (@Eq.refl Bool Bool.true)).1 (ec73359_12445_1_937 q p))

private theorem ec73359_12445_1_1397 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_508 q p) (ec73359_12445_1_479 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_700 ec73359_12445_1_531) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1317 q p (ec73359_12445_1_1047 q p)

private theorem ec73359_12445_1_1398 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_435 ec73359_12445_1_535) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1129 q p (ec73359_12445_1_1249 q p)

private theorem ec73359_12445_1_1399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 5872019199)) ec73359_12445_1_657) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_657 Bool.false (nat_lit 5872019199) (ec73359_12445_1_1392 q p)

private theorem ec73359_12445_1_1400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_676 ec73359_12445_1_652) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_676 ec73359_12445_1_652 Bool.false Bool.false (ec73359_12445_1_1389 q p)

private theorem ec73359_12445_1_1401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_643) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_643 Bool.false (nat_lit 419430399) (ec73359_12445_1_1395 q p)

private theorem ec73359_12445_1_1402 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_593 ec73359_12445_1_333) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1267 q p (ec73359_12445_1_1126 q p)

private theorem ec73359_12445_1_1403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_594 ec73359_12445_1_611) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1219 q p (ec73359_12445_1_1162 q p)

private theorem ec73359_12445_1_1404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_739) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_739 Bool.false (nat_lit 199) (ec73359_12445_1_1396 q p)

private theorem ec73359_12445_1_1405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_771 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_667 ec73359_12445_1_771) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_667 ec73359_12445_1_771 Bool.false Bool.false (ec73359_12445_1_1399 q p)

private theorem ec73359_12445_1_1406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_736 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_695 ec73359_12445_1_736) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_695 ec73359_12445_1_736 Bool.true Bool.true (ec73359_12445_1_1402 q p)

private theorem ec73359_12445_1_1407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_244 q p) (ec73359_12445_1_230 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_351 ec73359_12445_1_481) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1315 q p (ec73359_12445_1_1098 q p)

private theorem ec73359_12445_1_1408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_497 ec73359_12445_1_691) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1368 q p ((ec73359_12445_1_108 q (ec73359_12445_1_373 q p)).2.2.2.2.2.2.2.2.2.2.1 (ec73359_12445_1_966 q p))

private theorem ec73359_12445_1_1409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_351 ec73359_12445_1_481) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1407 q p (ec73359_12445_1_226 q p)

private theorem ec73359_12445_1_1410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_672 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_656 ec73359_12445_1_672) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_656 ec73359_12445_1_672 Bool.false Bool.false (ec73359_12445_1_1401 q p)

private theorem ec73359_12445_1_1411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_741 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_749 ec73359_12445_1_741) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_749 ec73359_12445_1_741 Bool.false Bool.false (ec73359_12445_1_1403 q p)

private theorem ec73359_12445_1_1412 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_223 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec73359_12445_1_41 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_399 ec73359_12445_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1277 q p (ec73359_12445_1_1145 q p)

private theorem ec73359_12445_1_1413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_399 ec73359_12445_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1412 q p (ec73359_12445_1_175 q p).2.1

private theorem ec73359_12445_1_1414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_25 ec73359_12445_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_401 ec73359_12445_1_493) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1285 q p (ec73359_12445_1_1140 q p)

private theorem ec73359_12445_1_1415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_401 ec73359_12445_1_493) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1414 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec73359_12445_1_1416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_29 ec73359_12445_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_456 ec73359_12445_1_414) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1199 q p (ec73359_12445_1_1201 q p)

private theorem ec73359_12445_1_1417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_456 ec73359_12445_1_414) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1416 q p ec73359_12445_1_107

private theorem ec73359_12445_1_1418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_424 q p) (ec73359_12445_1_400 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_702 ec73359_12445_1_512) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1306 q p (ec73359_12445_1_1114 q p)

private theorem ec73359_12445_1_1419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 399)) ec73359_12445_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_608 Bool.false (nat_lit 399) (ec73359_12445_1_1409 q p)

private theorem ec73359_12445_1_1420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_744) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_744 Bool.false (nat_lit 199) (ec73359_12445_1_1408 q p)

private theorem ec73359_12445_1_1421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 23488089599)) ec73359_12445_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_635 Bool.false (nat_lit 23488089599) (ec73359_12445_1_1415 q p)

private theorem ec73359_12445_1_1422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_615) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_615 Bool.false (nat_lit 199) (ec73359_12445_1_1413 q p)

private theorem ec73359_12445_1_1423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 975999)) ec73359_12445_1_617) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_617 Bool.false (nat_lit 975999) (ec73359_12445_1_1417 q p)

private theorem ec73359_12445_1_1424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29)) (Nat.add ec73359_12445_1_436 ec73359_12445_1_412) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1214 q p (ec73359_12445_1_1202 q p)

private theorem ec73359_12445_1_1425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_12445_1_111 q)) (ec73359_12445_1_97 q ec73359_12445_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_560 ec73359_12445_1_664) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_896 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_12445_1_111 q)) (ec73359_12445_1_97 q ec73359_12445_1_103) ec73359_12445_1_560 ec73359_12445_1_664 (ec73359_12445_1_905 q p (ec73359_12445_1_111 q) ec73359_12445_1_559 (nat_lit 65536) (ec73359_12445_1_890 q p ec73359_12445_1_318 (ec73359_12445_1_111 q) (ec73359_12445_1_876 q p) (ec73359_12445_1_957 q p))) (ec73359_12445_1_1373 q p)

private theorem ec73359_12445_1_1426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_700 ec73359_12445_1_531) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1397 q p (ec73359_12445_1_959 q p)

private theorem ec73359_12445_1_1427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_747 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_748 ec73359_12445_1_747) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_748 ec73359_12445_1_747 Bool.false Bool.false (ec73359_12445_1_1420 q p)

private theorem ec73359_12445_1_1428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_782 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_640 ec73359_12445_1_782) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_640 ec73359_12445_1_782 Bool.false Bool.false (ec73359_12445_1_1421 q p)

private theorem ec73359_12445_1_1429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12445_1_912 q p) ec73359_12445_1_30 ec73359_12445_1_390 → @Eq Real ec73359_12445_1_30 ec73359_12445_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_607 ec73359_12445_1_390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_923 q p ec73359_12445_1_147 ec73359_12445_1_30 ec73359_12445_1_607 ec73359_12445_1_390 (ec73359_12445_1_1424 q p)

private theorem ec73359_12445_1_1430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_628 ec73359_12445_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1149 q p (ec73359_12445_1_1307 q p)

private theorem ec73359_12445_1_1431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_626 ec73359_12445_1_794) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_626 ec73359_12445_1_794 Bool.false Bool.false (ec73359_12445_1_1423 q p)

private theorem ec73359_12445_1_1432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12445_1_234 ec73359_12445_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_408 ec73359_12445_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1303 q p (ec73359_12445_1_1165 q p)

private theorem ec73359_12445_1_1433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_408 ec73359_12445_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1432 q p ec73359_12445_1_164

private theorem ec73359_12445_1_1434 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_757) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_757 Bool.false (nat_lit 419430399) (ec73359_12445_1_1426 q p)

private theorem ec73359_12445_1_1435 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_702 ec73359_12445_1_512) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1418 q p (ec73359_12445_1_949 q p)

private theorem ec73359_12445_1_1436 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_25 ec73359_12445_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_360 ec73359_12445_1_428) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1276 q p (ec73359_12445_1_1187 q p)

private theorem ec73359_12445_1_1437 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_360 ec73359_12445_1_428) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1436 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec73359_12445_1_1438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_560 ec73359_12445_1_664) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1425 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec73359_12445_1_59 q)).2.1 (ec73359_12445_1_945 q p))

private theorem ec73359_12445_1_1439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 91750349)) ec73359_12445_1_637) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_637 Bool.false (nat_lit 91750349) (ec73359_12445_1_1433 q p)

private theorem ec73359_12445_1_1440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12445_1_234 ec73359_12445_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_384 ec73359_12445_1_460) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1302 q p (ec73359_12445_1_1186 q p)

private theorem ec73359_12445_1_1441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_384 ec73359_12445_1_460) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1440 q p ec73359_12445_1_164

private theorem ec73359_12445_1_1442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_752) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_752 Bool.false (nat_lit 419430399) (ec73359_12445_1_1435 q p)

private theorem ec73359_12445_1_1443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 3903999)) ec73359_12445_1_592) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_592 Bool.false (nat_lit 3903999) (ec73359_12445_1_1437 q p)

private theorem ec73359_12445_1_1444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_766 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_758 ec73359_12445_1_766) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_758 ec73359_12445_1_766 Bool.false Bool.false (ec73359_12445_1_1434 q p)

private theorem ec73359_12445_1_1445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_563 ec73359_12445_1_613) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1338 q p (ec73359_12445_1_1136 q p)

private theorem ec73359_12445_1_1446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_12445_1_751) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_751 Bool.true (nat_lit 6399) (ec73359_12445_1_1438 q p)

private theorem ec73359_12445_1_1447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 15249)) ec73359_12445_1_601) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_601 Bool.false (nat_lit 15249) (ec73359_12445_1_1441 q p)

private theorem ec73359_12445_1_1448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_707 ec73359_12445_1_527) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1256 q p (ec73359_12445_1_1243 q p)

private theorem ec73359_12445_1_1449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_755 ec73359_12445_1_822) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_755 ec73359_12445_1_822 Bool.false Bool.false (ec73359_12445_1_1442 q p)

private theorem ec73359_12445_1_1450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_221 q p) (ec73359_12445_1_92 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_413 ec73359_12445_1_437) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1266 q p (ec73359_12445_1_1239 q p)

private theorem ec73359_12445_1_1451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_413 ec73359_12445_1_437) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1450 q p (ec73359_12445_1_178 q p)

private theorem ec73359_12445_1_1452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_762 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_753 ec73359_12445_1_762) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_753 ec73359_12445_1_762 Bool.true Bool.false (ec73359_12445_1_1446 q p)

private theorem ec73359_12445_1_1453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_721 ec73359_12445_1_723) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1268 q p (ec73359_12445_1_1235 q p)

private theorem ec73359_12445_1_1454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_742 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_612 ec73359_12445_1_742) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_612 ec73359_12445_1_742 Bool.false Bool.false (ec73359_12445_1_1447 q p)

private theorem ec73359_12445_1_1455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 199)) ec73359_12445_1_759) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_759 Bool.false (nat_lit 199) (ec73359_12445_1_1448 q p)

private theorem ec73359_12445_1_1456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_609) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_609 Bool.false (nat_lit 419430399) (ec73359_12445_1_1451 q p)

private theorem ec73359_12445_1_1457 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 895423771068) ec73359_12445_1_354 (Nat.add (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) (Nat.mul (Nat.succ n) (Nat.add (ec73359_12445_1_355 ec73359_12445_1_268) (Nat.add ec73359_12445_1_555 ec73359_12445_1_407))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_542 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1378 q p (ec73359_12445_1_1049 q p)

private theorem ec73359_12445_1_1458 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 895423771068) ec73359_12445_1_354 (Nat.add (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) (Nat.mul (Nat.succ (nat_lit 419430399)) (Nat.add (ec73359_12445_1_355 ec73359_12445_1_268) (Nat.add ec73359_12445_1_555 ec73359_12445_1_407))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_542 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1457 q p (nat_lit 419430399)

private theorem ec73359_12445_1_1459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) Bool.true → @LT.lt Real Real.instLT (ec73359_12445_1_542 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1458 q p (@Eq.refl Bool Bool.true)

private theorem ec73359_12445_1_1460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_440 ec73359_12445_1_382) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1264 q p (ec73359_12445_1_1279 q p)

private theorem ec73359_12445_1_1461 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_440 ec73359_12445_1_382) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1460 q p (ec73359_12445_1_177 q p)

private theorem ec73359_12445_1_1462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_761 ec73359_12445_1_797) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_761 ec73359_12445_1_797 Bool.false Bool.false (ec73359_12445_1_1455 q p)

private theorem ec73359_12445_1_1463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_12445_1_678 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_478 q p) ec73359_12445_1_242) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_525 ec73359_12445_1_632) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1018 q p (ec73359_12445_1_1393 q p)

private theorem ec73359_12445_1_1464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12445_1_218 q p) (ec73359_12445_1_75 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_352 ec73359_12445_1_402) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1298 q p (ec73359_12445_1_1252 q p)

private theorem ec73359_12445_1_1465 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_352 ec73359_12445_1_402) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1464 q p (ec73359_12445_1_177 q p)

private theorem ec73359_12445_1_1466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_12445_1_597) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_597 Bool.false (nat_lit 419430399) (ec73359_12445_1_1461 q p)

private theorem ec73359_12445_1_1467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 399)) ec73359_12445_1_581) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_581 Bool.false (nat_lit 399) (ec73359_12445_1_1465 q p)

private theorem ec73359_12445_1_1468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_606 ec73359_12445_1_618) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_606 ec73359_12445_1_618 Bool.false Bool.false (ec73359_12445_1_1466 q p)

private theorem ec73359_12445_1_1469 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_574 ec73359_12445_1_584) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1309 q p (ec73359_12445_1_1269 q p)

private theorem ec73359_12445_1_1470 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_595 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_586 ec73359_12445_1_595) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_586 ec73359_12445_1_595 Bool.false Bool.false (ec73359_12445_1_1467 q p)

private theorem ec73359_12445_1_1471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_711 ec73359_12445_1_605) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1350 q p (ec73359_12445_1_1192 q p)

private theorem ec73359_12445_1_1472 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_729 ec73359_12445_1_754) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_729 ec73359_12445_1_754 Bool.false Bool.false (ec73359_12445_1_1469 q p)

private theorem ec73359_12445_1_1473 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec73359_12445_1_110 ec73359_12445_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_353 ec73359_12445_1_378) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1324 q p (ec73359_12445_1_1273 q p)

private theorem ec73359_12445_1_1474 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_353 ec73359_12445_1_378) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1473 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec73359_12445_1_1475 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec73359_12445_1_110 ec73359_12445_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_371 ec73359_12445_1_418) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1323 q p (ec73359_12445_1_1282 q p)

private theorem ec73359_12445_1_1476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_371 ec73359_12445_1_418) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1475 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec73359_12445_1_1477 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_823 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_778 ec73359_12445_1_823) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_778 ec73359_12445_1_823 Bool.false Bool.false (ec73359_12445_1_1471 q p)

private theorem ec73359_12445_1_1478 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 129622)) ec73359_12445_1_575) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_575 Bool.true (nat_lit 129622) (ec73359_12445_1_1474 q p)

private theorem ec73359_12445_1_1479 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 746323542)) ec73359_12445_1_591) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_591 Bool.true (nat_lit 746323542) (ec73359_12445_1_1476 q p)

private theorem ec73359_12445_1_1480 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_583 ec73359_12445_1_619) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_583 ec73359_12445_1_619 Bool.true Bool.false (ec73359_12445_1_1478 q p)

private theorem ec73359_12445_1_1481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_772 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_596 ec73359_12445_1_772) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_596 ec73359_12445_1_772 Bool.true Bool.false (ec73359_12445_1_1479 q p)

private theorem ec73359_12445_1_1482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_698 ec73359_12445_1_405) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1339 q p (ec73359_12445_1_1330 q p)

private theorem ec73359_12445_1_1483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_72 ec73359_12445_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_671 ec73359_12445_1_453) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1385 q p (ec73359_12445_1_1195 q p)

private theorem ec73359_12445_1_1484 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_671 ec73359_12445_1_453) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1483 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec73359_12445_1_1485 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_673 ec73359_12445_1_369) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1345 q p (ec73359_12445_1_1331 q p)

private theorem ec73359_12445_1_1486 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_701 ec73359_12445_1_696) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1351 q p (ec73359_12445_1_1318 q p)

private theorem ec73359_12445_1_1487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_804 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_735 ec73359_12445_1_804) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_735 ec73359_12445_1_804 Bool.true Bool.true (ec73359_12445_1_1482 q p)

private theorem ec73359_12445_1_1488 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_12445_1_728) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_728 Bool.false (nat_lit 6399) (ec73359_12445_1_1484 q p)

private theorem ec73359_12445_1_1489 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_746 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_720 ec73359_12445_1_746) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_720 ec73359_12445_1_746 Bool.true Bool.true (ec73359_12445_1_1485 q p)

private theorem ec73359_12445_1_1490 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_30 ec73359_12445_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_661 ec73359_12445_1_438) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1390 q p (ec73359_12445_1_1211 q p)

private theorem ec73359_12445_1_1491 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_661 ec73359_12445_1_438) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1490 q p ec73359_12445_1_159

private theorem ec73359_12445_1_1492 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.mul (Nat.succ (nat_lit 5872019199)) ec73359_12445_1_725) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_902 q p ec73359_12445_1_725 Bool.false (nat_lit 5872019199) (ec73359_12445_1_1491 q p)

private theorem ec73359_12445_1_1493 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_733 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_727 ec73359_12445_1_733) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_727 ec73359_12445_1_733 Bool.false Bool.false (ec73359_12445_1_1492 q p)

private theorem ec73359_12445_1_1494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_634 ec73359_12445_1_805) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1148 q p (ec73359_12445_1_1453 q p)

private theorem ec73359_12445_1_1495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12445_1_30 ec73359_12445_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_607 ec73359_12445_1_390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1429 q p (ec73359_12445_1_1217 q p)

private theorem ec73359_12445_1_1496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_607 ec73359_12445_1_390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1495 q p ec73359_12445_1_159

private theorem ec73359_12445_1_1497 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.mul (Nat.succ (nat_lit 975999)) ec73359_12445_1_712) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_920 q p ec73359_12445_1_712 Bool.false (nat_lit 975999) (ec73359_12445_1_1496 q p)

private theorem ec73359_12445_1_1498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_674 ec73359_12445_1_629) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1365 q p (ec73359_12445_1_1422 q p)

private theorem ec73359_12445_1_1499 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_656 ec73359_12445_1_672) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1410 q p (ec73359_12445_1_1380 q p)

private theorem ec73359_12445_1_1500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_758 ec73359_12445_1_766) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1444 q p (ec73359_12445_1_1360 q p)

private theorem ec73359_12445_1_1501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_748 ec73359_12445_1_747) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1427 q p (ec73359_12445_1_1382 q p)

private theorem ec73359_12445_1_1502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_831 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_815 ec73359_12445_1_831) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_815 ec73359_12445_1_831 Bool.false Bool.false (ec73359_12445_1_1501 q p)

private theorem ec73359_12445_1_1503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_753 ec73359_12445_1_762) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1452 q p (ec73359_12445_1_1369 q p)

private theorem ec73359_12445_1_1504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_749 ec73359_12445_1_741) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1411 q p (ec73359_12445_1_1430 q p)

private theorem ec73359_12445_1_1505 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_676 ec73359_12445_1_652) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1400 q p (ec73359_12445_1_1439 q p)

private theorem ec73359_12445_1_1506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_695 ec73359_12445_1_736) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1406 q p (ec73359_12445_1_1445 q p)

private theorem ec73359_12445_1_1507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_612 ec73359_12445_1_742) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1454 q p (ec73359_12445_1_1404 q p)

private theorem ec73359_12445_1_1508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_814 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_798 ec73359_12445_1_814) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_798 ec73359_12445_1_814 Bool.true Bool.false (ec73359_12445_1_1506 q p)

private theorem ec73359_12445_1_1509 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_729 ec73359_12445_1_754) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1472 q p (ec73359_12445_1_1379 q p)

private theorem ec73359_12445_1_1510 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_812 ec73359_12445_1_858) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_812 ec73359_12445_1_858 Bool.false Bool.false (ec73359_12445_1_1509 q p)

private theorem ec73359_12445_1_1511 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_680 ec73359_12445_1_714) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1326 q p (ec73359_12445_1_1497 q p)

private theorem ec73359_12445_1_1512 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_816 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_790 ec73359_12445_1_816) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_790 ec73359_12445_1_816 Bool.false Bool.false (ec73359_12445_1_1511 q p)

private theorem ec73359_12445_1_1513 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_583 ec73359_12445_1_619) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1480 q p (ec73359_12445_1_1419 q p)

private theorem ec73359_12445_1_1514 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_586 ec73359_12445_1_595) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1470 q p (ec73359_12445_1_1443 q p)

private theorem ec73359_12445_1_1515 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_738 ec73359_12445_1_806) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_738 ec73359_12445_1_806 Bool.false Bool.false (ec73359_12445_1_1514 q p)

private theorem ec73359_12445_1_1516 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_606 ec73359_12445_1_618) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1468 q p (ec73359_12445_1_1456 q p)

private theorem ec73359_12445_1_1517 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_640 ec73359_12445_1_782) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1428 q p (ec73359_12445_1_1486 q p)

private theorem ec73359_12445_1_1518 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_692 ec73359_12445_1_819) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1349 q p (ec73359_12445_1_1503 q p)

private theorem ec73359_12445_1_1519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_654 ec73359_12445_1_768) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1383 q p (ec73359_12445_1_1498 q p)

private theorem ec73359_12445_1_1520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_833 ec73359_12445_1_840) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_833 ec73359_12445_1_840 Bool.true Bool.false (ec73359_12445_1_1518 q p)

private theorem ec73359_12445_1_1521 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_778 ec73359_12445_1_823) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1477 q p (ec73359_12445_1_1494 q p)

private theorem ec73359_12445_1_1522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_727 ec73359_12445_1_733) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1493 q p (ec73359_12445_1_1488 q p)

private theorem ec73359_12445_1_1523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_808 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_807 ec73359_12445_1_808) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_807 ec73359_12445_1_808 Bool.false Bool.false (ec73359_12445_1_1522 q p)

private theorem ec73359_12445_1_1524 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_755 ec73359_12445_1_822) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1449 q p (ec73359_12445_1_1500 q p)

private theorem ec73359_12445_1_1525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_667 ec73359_12445_1_771) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1405 q p (ec73359_12445_1_1505 q p)

private theorem ec73359_12445_1_1526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_626 ec73359_12445_1_794) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1431 q p (ec73359_12445_1_1507 q p)

private theorem ec73359_12445_1_1527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_596 ec73359_12445_1_772) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1481 q p (ec73359_12445_1_1499 q p)

private theorem ec73359_12445_1_1528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_683 ec73359_12445_1_756) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1372 q p (ec73359_12445_1_1516 q p)

private theorem ec73359_12445_1_1529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_813 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_802 ec73359_12445_1_813) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_802 ec73359_12445_1_813 Bool.false Bool.false (ec73359_12445_1_1528 q p)

private theorem ec73359_12445_1_1530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_720 ec73359_12445_1_746) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1489 q p (ec73359_12445_1_1513 q p)

private theorem ec73359_12445_1_1531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_810 ec73359_12445_1_832) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_810 ec73359_12445_1_832 Bool.true Bool.false (ec73359_12445_1_1530 q p)

private theorem ec73359_12445_1_1532 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_798 ec73359_12445_1_814) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1508 q p (ec73359_12445_1_1504 q p)

private theorem ec73359_12445_1_1533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) ec73359_12445_1_928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_854 q p ec73359_12445_1_873 ec73359_12445_1_928 Bool.true Bool.false (ec73359_12445_1_1532 q p)

private theorem ec73359_12445_1_1534 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_735 ec73359_12445_1_804) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1487 q p (ec73359_12445_1_1527 q p)

private theorem ec73359_12445_1_1535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_829 ec73359_12445_1_877) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_829 ec73359_12445_1_877 Bool.true Bool.false (ec73359_12445_1_1534 q p)

private theorem ec73359_12445_1_1536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_812 ec73359_12445_1_858) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1510 q p (ec73359_12445_1_1521 q p)

private theorem ec73359_12445_1_1537 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_738 ec73359_12445_1_806) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1515 q p (ec73359_12445_1_1519 q p)

private theorem ec73359_12445_1_1538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_790 ec73359_12445_1_816) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1512 q p (ec73359_12445_1_1526 q p)

private theorem ec73359_12445_1_1539 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_888 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_856 ec73359_12445_1_888) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_856 ec73359_12445_1_888 Bool.false Bool.false (ec73359_12445_1_1538 q p)

private theorem ec73359_12445_1_1540 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_802 ec73359_12445_1_813) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1529 q p (ec73359_12445_1_1517 q p)

private theorem ec73359_12445_1_1541 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_833 ec73359_12445_1_840) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1520 q p (ec73359_12445_1_1524 q p)

private theorem ec73359_12445_1_1542 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_807 ec73359_12445_1_808) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1523 q p (ec73359_12445_1_1525 q p)

private theorem ec73359_12445_1_1543 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_930 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_874 ec73359_12445_1_930) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_874 ec73359_12445_1_930 Bool.false Bool.true (ec73359_12445_1_1542 q p)

private theorem ec73359_12445_1_1544 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_810 ec73359_12445_1_832) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1531 q p (ec73359_12445_1_1537 q p)

private theorem ec73359_12445_1_1545 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) ec73359_12445_1_940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_912 q p) (Nat.add ec73359_12445_1_886 ec73359_12445_1_940) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_924 q p ec73359_12445_1_886 ec73359_12445_1_940 Bool.true Bool.false (ec73359_12445_1_1544 q p)

private theorem ec73359_12445_1_1546 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_842 q p) (Nat.add ec73359_12445_1_873 ec73359_12445_1_928) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1533 q p (ec73359_12445_1_1536 q p)

private theorem ec73359_12445_1_1547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12445_1_375 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1247 q p (ec73359_12445_1_1546 q p)

private theorem ec73359_12445_1_1548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), ec73359_12445_1_502 q p (ec73359_12445_1_245 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec73359_12445_1_502 q p (ec73359_12445_1_245 q p)) (ec73359_12445_1_508 q p) (ec73359_12445_1_375 q p) (ec73359_12445_1_40 (nat_lit 4) (ec73359_12445_1_491 q p) (ec73359_12445_1_236 q p) (ec73359_12445_1_958 q p)) (ec73359_12445_1_1547 q p)

private theorem ec73359_12445_1_1549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12445_1_245 q p) (ec73359_12445_1_491 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_495 q p (ec73359_12445_1_245 q p) (ec73359_12445_1_1548 q p)

private theorem ec73359_12445_1_1550 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_262 ec73359_12445_1_200) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1106 q p (ec73359_12445_1_1549 q p)

private theorem ec73359_12445_1_1551 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_829 ec73359_12445_1_877) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1535 q p (ec73359_12445_1_1540 q p)

private theorem ec73359_12445_1_1552 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) ec73359_12445_1_941 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_901 q p ec73359_12445_1_931 ec73359_12445_1_941 Bool.true Bool.true (ec73359_12445_1_1551 q p)

private theorem ec73359_12445_1_1553 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_874 ec73359_12445_1_930) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1543 q p (ec73359_12445_1_1541 q p)

private theorem ec73359_12445_1_1554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_894 q p) (Nat.add ec73359_12445_1_931 ec73359_12445_1_941) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1552 q p (ec73359_12445_1_1553 q p)

private theorem ec73359_12445_1_1555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12445_1_542 q p) (ec73359_12445_1_508 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1459 q p (ec73359_12445_1_1554 q p)

private theorem ec73359_12445_1_1556 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), ec73359_12445_1_502 q p (ec73359_12445_1_431 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec73359_12445_1_502 q p (ec73359_12445_1_431 q p)) (ec73359_12445_1_508 q p) (ec73359_12445_1_542 q p) (ec73359_12445_1_40 (nat_lit 8) (ec73359_12445_1_491 q p) (ec73359_12445_1_410 q p) (ec73359_12445_1_958 q p)) (ec73359_12445_1_1555 q p)

private theorem ec73359_12445_1_1557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12445_1_431 q p) (ec73359_12445_1_491 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_495 q p (ec73359_12445_1_431 q p) (ec73359_12445_1_1556 q p)

private theorem ec73359_12445_1_1558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_273 ec73359_12445_1_200) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1073 q p (ec73359_12445_1_1557 q p)

private theorem ec73359_12445_1_1559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec73359_12445_1_393) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_867 q p ec73359_12445_1_393 Bool.true (nat_lit 2) (ec73359_12445_1_1558 q p)

private theorem ec73359_12445_1_1560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) ec73359_12445_1_363 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_420 ec73359_12445_1_363) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_865 q p ec73359_12445_1_420 ec73359_12445_1_363 Bool.true Bool.true (ec73359_12445_1_1559 q p)

private theorem ec73359_12445_1_1561 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_420 ec73359_12445_1_363) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1560 q p (ec73359_12445_1_1550 q p)

private theorem ec73359_12445_1_1562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add ec73359_12445_1_582 ec73359_12445_1_589) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1218 q p (ec73359_12445_1_1561 q p)

private theorem ec73359_12445_1_1564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12445_1_860 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_865 q p

private theorem ec73359_12445_1_1566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec73359_12445_1_713 q p) (ec73359_12445_1_573 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec73359_12445_1_713 q p) (ec73359_12445_1_573 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p) (Nat.add ec73359_12445_1_886 ec73359_12445_1_940) (ec73359_12445_1_1545 q p (ec73359_12445_1_1539 q p (ec73359_12445_1_1502 q p (ec73359_12445_1_1462 q p (ec73359_12445_1_1364 q p (ec73359_12445_1_920 q p ec73359_12445_1_726 Bool.false (nat_lit 199) (ec73359_12445_1_1463 q p (ec73359_12445_1_1244 q p (ec73359_12445_1_1124 q p (ec73359_12445_1_1564 q p ec73359_12445_1_780 ec73359_12445_1_734 Bool.true Bool.true (ec73359_12445_1_1564 q p ec73359_12445_1_705 ec73359_12445_1_668 Bool.true Bool.false (ec73359_12445_1_1564 q p ec73359_12445_1_507 ec73359_12445_1_556 Bool.true Bool.false (ec73359_12445_1_867 q p ec73359_12445_1_483 Bool.true (nat_lit 15) (ec73359_12445_1_870 q p (ec73359_12445_1_1565 q p) (ec73359_12445_1_1563 q p) ec73359_12445_1_279 ec73359_12445_1_285 (ec73359_12445_1_864 q p ec73359_12445_1_169 (ec73359_12445_1_1565 q p) (ec73359_12445_1_821 q p) (ec73359_12445_1_943 q p)) (ec73359_12445_1_863 q p ec73359_12445_1_179 (ec73359_12445_1_1563 q p) (ec73359_12445_1_830 q p) (ec73359_12445_1_861 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73359_12445_1_1563 q p) (ec73359_12445_1_1565 q p) h))) (ec73359_12445_1_1147 q p)) (ec73359_12445_1_1398 q p)) (ec73359_12445_1_1562 q p))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma strip_cost_q846_oai :
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + (p.B ^ 110)⁻¹ ≤
      p.c * p.sigma * (p.B⁻¹ / 4) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec73359_12445_1_713 q p) (ec73359_12445_1_573 q p)) (ec73359_12445_1_1566 q p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.strip_cost_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.strip_cost_q846_oai
