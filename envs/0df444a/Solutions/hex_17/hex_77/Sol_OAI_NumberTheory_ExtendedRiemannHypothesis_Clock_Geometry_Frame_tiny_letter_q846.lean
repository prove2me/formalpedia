-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_letter_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:40:46.962621+00:00
-- url     : https://prove2.me/submissions/4faad42d-5108-4c09-857e-5a20682d737d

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
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Motion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Frame

variable (c : Frame p)

private theorem ec24571_2517_1_33 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec24571_2517_1_25) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec24571_2517_1_25 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec24571_2517_1_25

private theorem ec24571_2517_1_48 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_21 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (@LE.le Real Real.instLE (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec24571_2517_1_21 p)

private theorem ec24571_2517_1_51 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (@LE.le Real Real.instLE (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2517_1_48 p).2

private theorem ec24571_2517_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec24571_2517_1_25) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec24571_2517_1_25 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q_lower p)

private theorem ec24571_2517_1_105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec24571_2517_1_87 (ec24571_2517_1_21 p)) (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2517_1_87 (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec24571_2517_1_106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 ec24571_2517_1_29 ec24571_2517_1_99 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

private theorem ec24571_2517_1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

private theorem ec24571_2517_1_108 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

private theorem ec24571_2517_1_134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24571_2517_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec24571_2517_1_53 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2517_1_94 p) (ec24571_2517_1_53 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2517_1_32 (ec24571_2517_1_53 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec24571_2517_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_90 p) ec24571_2517_1_96) (ec24571_2517_1_90 p) Bool.false (nat_lit 1) (nat_lit 100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec24571_2517_1_90 p) ec24571_2517_1_96 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec24571_2517_1_83 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec24571_2517_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec24571_2517_1_53 p) (ec24571_2517_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24571_2517_1_94 p) (ec24571_2517_1_53 p) (ec24571_2517_1_134 p)

private theorem ec24571_2517_1_193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 ec24571_2517_1_3 ec24571_2517_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72 ec24571_2517_1_106

private theorem ec24571_2517_1_306 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_52 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 (Nat.add ec24571_2517_1_74 ec24571_2517_1_82) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_52 (nat_lit 0) (ec24571_2517_1_38 ec24571_2517_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec24571_2517_1_110) (ec24571_2517_1_108 ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72 ec24571_2517_1_106) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24571_2517_1_110 ec24571_2517_1_74 ec24571_2517_1_82 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24571_2517_1_110 ec24571_2517_1_64 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24571_2517_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_32 (nat_lit 0) ec24571_2517_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec24571_2517_1_110) (ec24571_2517_1_107 (nat_lit 1) ec24571_2517_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec24571_2517_1_193) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24571_2517_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec24571_2517_1_32) ec24571_2517_1_52 ec24571_2517_1_60 ec24571_2517_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24571_2517_1_110 ec24571_2517_1_32 ec24571_2517_1_42 (nat_lit 1000000) (ec24571_2517_1_108 (nat_lit 1) ec24571_2517_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec24571_2517_1_193)) (ec24571_2517_1_107 ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72 ec24571_2517_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24571_2517_1_52 ec24571_2517_1_32 Bool.false (nat_lit 1000000) (nat_lit 0) ec24571_2517_1_33)))

private theorem ec24571_2517_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_21 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_52 (ec24571_2517_1_21 p) ec24571_2517_1_306 (ec24571_2517_1_69 p)

private theorem ec24571_2517_1_312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_53 p) (ec24571_2517_1_94 p) ((ec24571_2517_1_51 p).1 (ec24571_2517_1_308 p)) (ec24571_2517_1_190 p)

private theorem ec24571_2517_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_128 (ec24571_2517_1_314 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_17) ec24571_2517_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2517_1_17)) (Nat.mul n ec24571_2517_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P ec24571_2517_1_17 ec24571_2517_1_151

private theorem ec24571_2517_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_17 ec24571_2517_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2517_1_17) (Nat.mul n ec24571_2517_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_321 p P ec24571_2517_1_17 ec24571_2517_1_150

private theorem ec24571_2517_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_11) ec24571_2517_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2517_1_11)) (Nat.mul n ec24571_2517_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P ec24571_2517_1_11 ec24571_2517_1_212

private theorem ec24571_2517_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P) (ec24571_2517_1_317 p P)

private theorem ec24571_2517_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P) (ec24571_2517_1_317 p P)

private theorem ec24571_2517_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_124 (ec24571_2517_1_313 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P) (ec24571_2517_1_317 p P)

private theorem ec24571_2517_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_122 (ec24571_2517_1_311 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_122 ec24571_2517_1_18 (ec24571_2517_1_311 p P) (ec24571_2517_1_342 p P)

private theorem ec24571_2517_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_120 (ec24571_2517_1_310 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P) (ec24571_2517_1_343 p P)

private theorem ec24571_2517_1_345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_118 (ec24571_2517_1_307 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_118 ec24571_2517_1_10 (ec24571_2517_1_307 p P) (ec24571_2517_1_344 p P)

private theorem ec24571_2517_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_97 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_117 (ec24571_2517_1_97 p) (ec24571_2517_1_304 p P) (ec24571_2517_1_345 p P)

private theorem ec24571_2517_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_117 (ec24571_2517_1_304 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_117 (ec24571_2517_1_97 p) (ec24571_2517_1_304 p P) (ec24571_2517_1_345 p P)

private theorem ec24571_2517_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_18) ec24571_2517_1_211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18)) (Nat.add ec24571_2517_1_205 ec24571_2517_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P (ec24571_2517_1_97 p) ec24571_2517_1_18 ec24571_2517_1_205 ec24571_2517_1_211 (ec24571_2517_1_347 p P)

private theorem ec24571_2517_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_116 (ec24571_2517_1_302 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_116 (ec24571_2517_1_132 p) (ec24571_2517_1_302 p P) (ec24571_2517_1_349 p P)

private theorem ec24571_2517_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_116 (ec24571_2517_1_132 p) (ec24571_2517_1_302 p P) (ec24571_2517_1_349 p P)

private theorem ec24571_2517_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_115 (ec24571_2517_1_114 p) (ec24571_2517_1_300 p P) (ec24571_2517_1_351 p P)

private theorem ec24571_2517_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_115 (ec24571_2517_1_300 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_115 (ec24571_2517_1_114 p) (ec24571_2517_1_300 p P) (ec24571_2517_1_351 p P)

private theorem ec24571_2517_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_113 (ec24571_2517_1_298 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_113 ec24571_2517_1_68 (ec24571_2517_1_298 p P) (ec24571_2517_1_357 p P)

private theorem ec24571_2517_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18)) (Nat.add ec24571_2517_1_205 ec24571_2517_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_350 p P (ec24571_2517_1_319 p P ec24571_2517_1_122 ec24571_2517_1_18 (ec24571_2517_1_311 p P) (ec24571_2517_1_342 p P))

private theorem ec24571_2517_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_109 (ec24571_2517_1_45 p) (ec24571_2517_1_297 p P) (ec24571_2517_1_360 p P)

private theorem ec24571_2517_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_109 (ec24571_2517_1_297 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_109 (ec24571_2517_1_45 p) (ec24571_2517_1_297 p P) (ec24571_2517_1_360 p P)

private theorem ec24571_2517_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_132 p) ec24571_2517_1_199 → @Eq Real (ec24571_2517_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_260 ec24571_2517_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18) (ec24571_2517_1_132 p) ec24571_2517_1_260 ec24571_2517_1_199 (ec24571_2517_1_362 p P)

private theorem ec24571_2517_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_12) ec24571_2517_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12)) (Nat.add ec24571_2517_1_189 ec24571_2517_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P (ec24571_2517_1_45 p) ec24571_2517_1_12 ec24571_2517_1_189 ec24571_2517_1_209 (ec24571_2517_1_365 p P)

private theorem ec24571_2517_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_103 (ec24571_2517_1_296 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_103 (ec24571_2517_1_67 p) (ec24571_2517_1_296 p P) (ec24571_2517_1_366 p P)

private theorem ec24571_2517_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_102 (ec24571_2517_1_292 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_102 (ec24571_2517_1_16 p) (ec24571_2517_1_292 p P) (ec24571_2517_1_371 p P)

private theorem ec24571_2517_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_100 (ec24571_2517_1_289 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_100 (ec24571_2517_1_92 p) (ec24571_2517_1_289 p P) (ec24571_2517_1_377 p P)

private theorem ec24571_2517_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_98 (ec24571_2517_1_283 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_98 (ec24571_2517_1_172 p P) (ec24571_2517_1_283 p P) (ec24571_2517_1_382 p P)

private theorem ec24571_2517_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_91 (ec24571_2517_1_278 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_91 (ec24571_2517_1_121 P) (ec24571_2517_1_278 p P) (ec24571_2517_1_388 p P)

private theorem ec24571_2517_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12)) (Nat.add ec24571_2517_1_189 ec24571_2517_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_369 p P (ec24571_2517_1_319 p P ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P) (ec24571_2517_1_343 p P))

private theorem ec24571_2517_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_84 (ec24571_2517_1_266 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_84 (ec24571_2517_1_95 p) (ec24571_2517_1_266 p P) (ec24571_2517_1_389 p P)

private theorem ec24571_2517_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_114 p) ec24571_2517_1_195 → @Eq Real (ec24571_2517_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_258 ec24571_2517_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12) (ec24571_2517_1_114 p) ec24571_2517_1_258 ec24571_2517_1_195 (ec24571_2517_1_393 p P)

private theorem ec24571_2517_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_80 ec24571_2517_1_232 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_80 (ec24571_2517_1_171 p P) ec24571_2517_1_232 (ec24571_2517_1_396 p P)

private theorem ec24571_2517_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_79 ec24571_2517_1_218 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218 (ec24571_2517_1_403 p P)

private theorem ec24571_2517_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_79) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218 (ec24571_2517_1_403 p P)

private theorem ec24571_2517_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_79) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218 (ec24571_2517_1_403 p P)

private theorem ec24571_2517_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_77 ec24571_2517_1_186 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_77 ec24571_2517_1_93 ec24571_2517_1_186 (ec24571_2517_1_405 p P)

private theorem ec24571_2517_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_77) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_77 ec24571_2517_1_93 ec24571_2517_1_186 (ec24571_2517_1_405 p P)

private theorem ec24571_2517_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) ec24571_2517_1_155 → @Eq Real ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_161 ec24571_2517_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) ec24571_2517_1_161 ec24571_2517_1_155 (ec24571_2517_1_406 p P)

private theorem ec24571_2517_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157 (ec24571_2517_1_409 p P)

private theorem ec24571_2517_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157 (ec24571_2517_1_409 p P)

private theorem ec24571_2517_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_71 ec24571_2517_1_157 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157 (ec24571_2517_1_409 p P)

private theorem ec24571_2517_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93)) (Nat.mul (nat_lit 594) ec24571_2517_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P ec24571_2517_1_93 ec24571_2517_1_153 (nat_lit 594) (ec24571_2517_1_410 p P)

private theorem ec24571_2517_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_260 ec24571_2517_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_367 p P (ec24571_2517_1_352 p P)

private theorem ec24571_2517_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_55 ec24571_2517_1_125 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_55 ec24571_2517_1_20 ec24571_2517_1_125 (ec24571_2517_1_415 p P)

private theorem ec24571_2517_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_55) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_55 ec24571_2517_1_20 ec24571_2517_1_125 (ec24571_2517_1_415 p P)

private theorem ec24571_2517_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17)) (Nat.mul (nat_lit 6) ec24571_2517_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_333 p P (nat_lit 6) (ec24571_2517_1_413 p P)

private theorem ec24571_2517_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) (Nat.mul (nat_lit 2) ec24571_2517_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_334 p P (nat_lit 2) (ec24571_2517_1_414 p P)

private theorem ec24571_2517_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17)) (Nat.mul (nat_lit 3) ec24571_2517_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_333 p P (nat_lit 3) (ec24571_2517_1_413 p P)

private theorem ec24571_2517_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) (Nat.mul (nat_lit 256) ec24571_2517_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_334 p P (nat_lit 256) (ec24571_2517_1_414 p P)

private theorem ec24571_2517_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) ec24571_2517_1_156 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_163 ec24571_2517_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_331 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) ec24571_2517_1_163 ec24571_2517_1_156 (ec24571_2517_1_416 p P)

private theorem ec24571_2517_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_260 ec24571_2517_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_418 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2517_1_127 p) (ec24571_2517_1_90 p) Bool.false (nat_lit 1) (nat_lit 100) (ec24571_2517_1_174 p) ((by decide +kernel))).1 (ec24571_2517_1_312 p))

private theorem ec24571_2517_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_43 ec24571_2517_1_111 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_43 ec24571_2517_1_54 ec24571_2517_1_111 (ec24571_2517_1_421 p P)

private theorem ec24571_2517_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_13 ec24571_2517_1_131 → @Eq Real ec24571_2517_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_158 ec24571_2517_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17) ec24571_2517_1_13 ec24571_2517_1_158 ec24571_2517_1_131 (ec24571_2517_1_424 p P)

private theorem ec24571_2517_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_14 ec24571_2517_1_143 → @Eq Real ec24571_2517_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_154 ec24571_2517_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17) ec24571_2517_1_14 ec24571_2517_1_154 ec24571_2517_1_143 (ec24571_2517_1_426 p P)

private theorem ec24571_2517_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) ec24571_2517_1_252 → @Eq Real ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_149 ec24571_2517_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) ec24571_2517_1_149 ec24571_2517_1_252 (ec24571_2517_1_423 p P)

private theorem ec24571_2517_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) (Nat.add ec24571_2517_1_216 ec24571_2517_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_330 p P ec24571_2517_1_31 ec24571_2517_1_19 ec24571_2517_1_216 ec24571_2517_1_162 (ec24571_2517_1_321 p P ec24571_2517_1_11 ec24571_2517_1_213 (nat_lit 2) (ec24571_2517_1_340 p P)) (ec24571_2517_1_407 p P)

private theorem ec24571_2517_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89 (ec24571_2517_1_432 p P)

private theorem ec24571_2517_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_24 ec24571_2517_1_89 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89 (ec24571_2517_1_432 p P)

private theorem ec24571_2517_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89 (ec24571_2517_1_432 p P)

private theorem ec24571_2517_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_5 ec24571_2517_1_65 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_5 ec24571_2517_1_32 ec24571_2517_1_65 (ec24571_2517_1_443 p P)

private theorem ec24571_2517_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P (nat_lit 1) ec24571_2517_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236784)) (ec24571_2517_1_449 p P)

private theorem ec24571_2517_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P (nat_lit 1) ec24571_2517_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236784)) (ec24571_2517_1_449 p P)

private theorem ec24571_2517_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14)) (Nat.add ec24571_2517_1_215 ec24571_2517_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P ec24571_2517_1_30 ec24571_2517_1_14 ec24571_2517_1_215 ec24571_2517_1_141 (ec24571_2517_1_335 p P (nat_lit 3) (ec24571_2517_1_341 p P)) (ec24571_2517_1_444 p P)

private theorem ec24571_2517_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_12 ec24571_2517_1_208 → @Eq Real ec24571_2517_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_239 ec24571_2517_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14) ec24571_2517_1_12 ec24571_2517_1_239 ec24571_2517_1_208 (ec24571_2517_1_474 p P)

private theorem ec24571_2517_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_258 ec24571_2517_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_399 p P (ec24571_2517_1_355 p P)

private theorem ec24571_2517_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13)) (Nat.add ec24571_2517_1_214 ec24571_2517_1_133) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P ec24571_2517_1_36 ec24571_2517_1_13 ec24571_2517_1_214 ec24571_2517_1_133 (ec24571_2517_1_335 p P (nat_lit 6) (ec24571_2517_1_341 p P)) (ec24571_2517_1_458 p P)

private theorem ec24571_2517_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_258 ec24571_2517_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_480 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2517_1_112 p) (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec24571_2517_1_105 p) ((by decide +kernel))).1 (ec24571_2517_1_308 p))

private theorem ec24571_2517_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_10 ec24571_2517_1_206 → @Eq Real ec24571_2517_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_237 ec24571_2517_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13) ec24571_2517_1_10 ec24571_2517_1_237 ec24571_2517_1_206 (ec24571_2517_1_482 p P)

private theorem ec24571_2517_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_239 ec24571_2517_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_478 p P (ec24571_2517_1_318 p P ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P) (ec24571_2517_1_343 p P))

private theorem ec24571_2517_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_239 ec24571_2517_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_490 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2517_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_237 ec24571_2517_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_484 p P (ec24571_2517_1_318 p P ec24571_2517_1_118 ec24571_2517_1_10 (ec24571_2517_1_307 p P) (ec24571_2517_1_344 p P))

private theorem ec24571_2517_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_237 ec24571_2517_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_499 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2517_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_161 ec24571_2517_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_412 p P (ec24571_2517_1_425 p P)

private theorem ec24571_2517_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_161 ec24571_2517_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_506 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2517_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_163 ec24571_2517_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_428 p P (ec24571_2517_1_427 p P)

private theorem ec24571_2517_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_163 ec24571_2517_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_509 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec24571_2517_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_154 ec24571_2517_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_436 p P (ec24571_2517_1_442 p P)

private theorem ec24571_2517_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_149 ec24571_2517_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_437 p P (ec24571_2517_1_439 p P)

private theorem ec24571_2517_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_154 ec24571_2517_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_515 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2517_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_149 ec24571_2517_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_516 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2517_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_158 ec24571_2517_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_435 p P (ec24571_2517_1_457 p P)

private theorem ec24571_2517_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_158 ec24571_2517_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_524 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2671_1_1 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec24571_2671_1_14 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2671_1_1 p).2

private theorem ec24571_2671_1_41 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec24571_2671_1_28 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec24571_2671_1_28 p)

private theorem ec24571_2671_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec24571_2671_1_31) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec24571_2671_1_31 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec24571_2671_1_31

private theorem ec24571_2671_1_74 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec24571_2671_1_75 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec24571_2671_1_35)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec24571_2671_1_35) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec24571_2671_1_35

private theorem ec24571_2671_1_76 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec24571_2671_1_39 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec24571_2671_1_39) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec24571_2671_1_39 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec24571_2671_1_85 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_34 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_34 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_34 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_34 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_34 p) → @LE.le Real Real.instLE (ec24571_2671_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_34 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_34 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec24571_2671_1_104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec24571_2671_1_31) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec24571_2671_1_31 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec24571_2671_1_121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec24571_2671_1_28 p) ec24571_2671_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec24571_2671_1_28 p) ec24571_2671_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec24571_2671_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_28 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LE.le Real Real.instLE (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec24571_2671_1_28 p) ec24571_2671_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec24571_2671_1_28 p) ec24571_2671_1_35 ((by decide +kernel))).2

private theorem ec24571_2671_1_125 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec24571_2671_1_119 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec24571_2671_1_119 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec24571_2671_1_119 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec24571_2671_1_126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec24571_2671_1_124 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_124 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec24571_2671_1_124 p)

private theorem ec24571_2671_1_133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec24571_2671_1_83 (ec24571_2671_1_36 p)) (ec24571_2671_1_36 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2671_1_83 (ec24571_2671_1_36 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec24571_2671_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec24571_2671_1_77 (ec24571_2671_1_34 p)) (ec24571_2671_1_34 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2671_1_77 (ec24571_2671_1_34 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec24571_2671_1_39)

private theorem ec24571_2671_1_154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_118 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec24571_2671_1_118 p) ec24571_2671_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec24571_2671_1_118 p) ec24571_2671_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec24571_2671_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_118 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_118 p) → @LE.le Real Real.instLE (ec24571_2671_1_118 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec24571_2671_1_118 p) ec24571_2671_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec24571_2671_1_118 p) ec24571_2671_1_37 ((by decide +kernel))).2

private theorem ec24571_2671_1_157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec24571_2671_1_129 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec24571_2671_1_129 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec24571_2671_1_1 p).1

private theorem ec24571_2671_1_159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_138 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LT.lt Real Real.instLT (ec24571_2671_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_138 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec24571_2671_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_138 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LE.le Real Real.instLE (ec24571_2671_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_138 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_28 p) → @LE.le Real Real.instLE (ec24571_2671_1_28 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_138 p) → @LE.le Real Real.instLE (ec24571_2671_1_138 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_28 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_138 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_28 p) (ec24571_2671_1_138 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_28 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_138 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2671_1_28 p) (ec24571_2671_1_138 p)

private theorem ec24571_2671_1_166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec24571_2671_1_130 (ec24571_2671_1_36 p)) (ec24571_2671_1_36 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2671_1_130 (ec24571_2671_1_36 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec24571_2671_1_168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152 ec24571_2671_1_40 ec24571_2671_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152

private theorem ec24571_2671_1_169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152

private theorem ec24571_2671_1_170 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152

private theorem ec24571_2671_1_189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) ec24571_2671_1_27 (ec24571_2671_1_183 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)

private theorem ec24571_2671_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p) ec24571_2671_1_33 (ec24571_2671_1_182 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p)

private theorem ec24571_2671_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)

private theorem ec24571_2671_1_192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p)

private theorem ec24571_2671_1_196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p)

private theorem ec24571_2671_1_198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)

private theorem ec24571_2671_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_195 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2671_1_195 p)

private theorem ec24571_2671_1_201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2671_1_195 p)

private theorem ec24571_2671_1_206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LT.lt Real Real.instLT (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LE.le Real Real.instLE (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LE.le Real Real.instLE (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LE.le Real Real.instLE (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_158 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_158 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)

private theorem ec24571_2671_1_208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LE.le Real Real.instLE (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_139 p) → @LE.le Real Real.instLE (ec24571_2671_1_139 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_158 p) → @LE.le Real Real.instLE (ec24571_2671_1_158 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_158 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_158 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2671_1_206 p).2.2.2.2

private theorem ec24571_2671_1_210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_32 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p)

private theorem ec24571_2671_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p) ec24571_2671_1_32 (ec24571_2671_1_204 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p)

private theorem ec24571_2671_1_214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_32 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p)

private theorem ec24571_2671_1_216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_195 p) ec24571_2671_1_109 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_195 p) (Nat.mul (Nat.succ n) ec24571_2671_1_109) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24571_2671_1_195 p) ec24571_2671_1_109

private theorem ec24571_2671_1_219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_212 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_212 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_212 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_212 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p))) (@LE.le Real Real.instLE (ec24571_2671_1_212 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec24571_2671_1_212 p)

private theorem ec24571_2671_1_220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_212 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_212 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_212 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p))) (@LE.le Real Real.instLE (ec24571_2671_1_212 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec24571_2671_1_212 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2671_1_219 p).2

private theorem ec24571_2671_1_228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_137 p) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_137 p) → @LE.le Real Real.instLE (ec24571_2671_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)).2.2.2.2.2

private theorem ec24571_2671_1_240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LT.lt Real Real.instLT (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LE.le Real Real.instLE (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)

private theorem ec24571_2671_1_243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_195 p) ec24571_2671_1_117 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_195 p) ec24571_2671_1_132 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_195 p) (Nat.add ec24571_2671_1_117 ec24571_2671_1_132) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2671_1_195 p) ec24571_2671_1_117 ec24571_2671_1_132

private theorem ec24571_2671_1_256 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152 ec24571_2671_1_2 ec24571_2671_1_110 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152 ec24571_2671_1_2 ec24571_2671_1_81 ec24571_2671_1_110 ec24571_2671_1_168

private theorem ec24571_2671_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_231 p) ec24571_2671_1_107) (ec24571_2671_1_231 p) Bool.false (nat_lit 1) (nat_lit 100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec24571_2671_1_231 p) ec24571_2671_1_107 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec24571_2671_1_80 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec24571_2671_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)) (ec24571_2671_1_36 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_27 ec24571_2671_1_11) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_198 p ec24571_2671_1_11 (ec24571_2671_1_36 p) (ec24571_2671_1_155 p) (ec24571_2671_1_189 p)

private theorem ec24571_2671_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p) ec24571_2671_1_4 (ec24571_2671_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p) ec24571_2671_1_4 (ec24571_2671_1_138 p) (ec24571_2671_1_103 p) (ec24571_2671_1_190 p)

private theorem ec24571_2671_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) ec24571_2671_1_11 (ec24571_2671_1_155 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) ec24571_2671_1_11 (ec24571_2671_1_36 p) (ec24571_2671_1_155 p) (ec24571_2671_1_189 p)

private theorem ec24571_2671_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p) ec24571_2671_1_10 (ec24571_2671_1_102 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p) ec24571_2671_1_10 (ec24571_2671_1_175 p) (ec24571_2671_1_102 p) (ec24571_2671_1_211 p)

private theorem ec24571_2671_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_29 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)

private theorem ec24571_2671_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) ec24571_2671_1_29 (ec24571_2671_1_348 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)

private theorem ec24571_2671_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_29 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)

private theorem ec24571_2671_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_353 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2671_1_353 p)

private theorem ec24571_2671_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_353 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2671_1_353 p)

private theorem ec24571_2671_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_27 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_191 p (nat_lit 1) (ec24571_2671_1_139 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec24571_2671_1_302 p)

private theorem ec24571_2671_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24571_2671_1_232 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec24571_2671_1_221 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2671_1_232 p) (ec24571_2671_1_221 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2671_1_45 (ec24571_2671_1_221 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec24571_2671_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_353 p) ec24571_2671_1_95 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_353 p) ec24571_2671_1_131 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_353 p) (Nat.add ec24571_2671_1_95 ec24571_2671_1_131) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2671_1_353 p) ec24571_2671_1_95 ec24571_2671_1_131

private theorem ec24571_2671_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec24571_2671_1_221 p) (ec24571_2671_1_232 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24571_2671_1_232 p) (ec24571_2671_1_221 p) (ec24571_2671_1_362 p)

private theorem ec24571_2671_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_195 p) (Nat.add ec24571_2671_1_108 ec24571_2671_1_65) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2671_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec24571_2671_1_36 p)) (ec24571_2671_1_139 p) ec24571_2671_1_108 ec24571_2671_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2671_1_195 p) (ec24571_2671_1_36 p) ec24571_2671_1_98 (nat_lit 10) (ec24571_2671_1_191 p ec24571_2671_1_11 (ec24571_2671_1_36 p) (ec24571_2671_1_155 p) (ec24571_2671_1_189 p))) (ec24571_2671_1_198 p (nat_lit 1) (ec24571_2671_1_139 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec24571_2671_1_302 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2671_1_139 p) (ec24571_2671_1_36 p) Bool.false (nat_lit 10) (nat_lit 0) (ec24571_2671_1_133 p))

private theorem ec24571_2671_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_262 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_29 ec24571_2671_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_354 p ec24571_2671_1_6 (ec24571_2671_1_262 p) (ec24571_2671_1_238 p) (ec24571_2671_1_352 p)

private theorem ec24571_2671_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) ec24571_2671_1_6 (ec24571_2671_1_238 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) ec24571_2671_1_6 (ec24571_2671_1_262 p) (ec24571_2671_1_238 p) (ec24571_2671_1_352 p)

private theorem ec24571_2671_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p)) (ec24571_2671_1_232 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_29 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_350 p (nat_lit 1) (ec24571_2671_1_232 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec24571_2671_1_462 p)

private theorem ec24571_2671_1_479 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_81 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec24571_2671_1_40 ec24571_2671_1_152 (Nat.add ec24571_2671_1_111 ec24571_2671_1_134) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_81 (nat_lit 0) (ec24571_2671_1_46 ec24571_2671_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec24571_2671_1_174) (ec24571_2671_1_169 ec24571_2671_1_2 ec24571_2671_1_81 ec24571_2671_1_110 ec24571_2671_1_168) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24571_2671_1_174 ec24571_2671_1_111 ec24571_2671_1_134 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24571_2671_1_174 ec24571_2671_1_94 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24571_2671_1_174 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_45 (nat_lit 0) ec24571_2671_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec24571_2671_1_174) (ec24571_2671_1_170 (nat_lit 1) ec24571_2671_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec24571_2671_1_256) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24571_2671_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec24571_2671_1_45) ec24571_2671_1_81 ec24571_2671_1_91 ec24571_2671_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24571_2671_1_174 ec24571_2671_1_45 ec24571_2671_1_67 (nat_lit 1000000) (ec24571_2671_1_169 (nat_lit 1) ec24571_2671_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec24571_2671_1_256)) (ec24571_2671_1_170 ec24571_2671_1_2 ec24571_2671_1_81 ec24571_2671_1_110 ec24571_2671_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24571_2671_1_81 ec24571_2671_1_45 Bool.false (nat_lit 1000000) (nat_lit 0) ec24571_2671_1_50)))

private theorem ec24571_2671_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_36 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_81 (ec24571_2671_1_36 p) ec24571_2671_1_479 (ec24571_2671_1_104 p)

private theorem ec24571_2671_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_28 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_36 p) (ec24571_2671_1_28 p) (ec24571_2671_1_482 p) (ec24571_2671_1_74 p)

private theorem ec24571_2671_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_146 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_145 p) (ec24571_2671_1_146 p) ((ec24571_2671_1_121 p).1 (ec24571_2671_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24571_2671_1_146 p) (ec24571_2671_1_145 p) (ec24571_2671_1_75 p))

private theorem ec24571_2671_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_34 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_146 p) (ec24571_2671_1_34 p) (ec24571_2671_1_489 p) (ec24571_2671_1_157 p)

private theorem ec24571_2671_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_353 p) (Nat.add ec24571_2671_1_61 ec24571_2671_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2671_1_353 p) (ec24571_2671_1_232 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec24571_2671_1_262 p)) ec24571_2671_1_61 ec24571_2671_1_106 (ec24571_2671_1_354 p (nat_lit 1) (ec24571_2671_1_232 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec24571_2671_1_462 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24571_2671_1_353 p) (ec24571_2671_1_262 p) ec24571_2671_1_84 (nat_lit 100) (ec24571_2671_1_350 p ec24571_2671_1_6 (ec24571_2671_1_262 p) (ec24571_2671_1_238 p) (ec24571_2671_1_352 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2671_1_262 p) (ec24571_2671_1_231 p) Bool.false (nat_lit 1) (nat_lit 99) (ec24571_2671_1_278 p))

private theorem ec24571_2671_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_138 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec24571_2671_1_33 (ec24571_2671_1_182 p) (Nat.add ec24571_2671_1_113 ec24571_2671_1_128) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_138 p) (nat_lit 0) (ec24571_2671_1_43 ec24571_2671_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2671_1_197 p)) (ec24571_2671_1_192 p ec24571_2671_1_4 (ec24571_2671_1_138 p) (ec24571_2671_1_103 p) (ec24571_2671_1_190 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2671_1_197 p) ec24571_2671_1_113 ec24571_2671_1_128 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24571_2671_1_197 p) ec24571_2671_1_97 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2671_1_197 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_34 p) (nat_lit 0) ec24571_2671_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2671_1_197 p)) (ec24571_2671_1_196 p (nat_lit 1) (ec24571_2671_1_34 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec24571_2671_1_300 p)) (ec24571_2671_1_492 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2671_1_197 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2671_1_34 p)) (ec24571_2671_1_138 p) ec24571_2671_1_96 ec24571_2671_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2671_1_197 p) (ec24571_2671_1_34 p) ec24571_2671_1_73 (nat_lit 4) (ec24571_2671_1_192 p (nat_lit 1) (ec24571_2671_1_34 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec24571_2671_1_300 p))) (ec24571_2671_1_196 p ec24571_2671_1_4 (ec24571_2671_1_138 p) (ec24571_2671_1_103 p) (ec24571_2671_1_190 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2671_1_138 p) (ec24571_2671_1_34 p) Bool.false (nat_lit 4) (nat_lit 0) (ec24571_2671_1_148 p))))

private theorem ec24571_2671_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_175 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec24571_2671_1_32 (ec24571_2671_1_204 p) (Nat.add ec24571_2671_1_115 ec24571_2671_1_135) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_175 p) (nat_lit 0) (ec24571_2671_1_42 ec24571_2671_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2671_1_215 p)) (ec24571_2671_1_210 p ec24571_2671_1_10 (ec24571_2671_1_175 p) (ec24571_2671_1_102 p) (ec24571_2671_1_211 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2671_1_215 p) ec24571_2671_1_115 ec24571_2671_1_135 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24571_2671_1_215 p) ec24571_2671_1_100 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2671_1_215 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_36 p) (nat_lit 0) ec24571_2671_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2671_1_215 p)) (ec24571_2671_1_214 p (nat_lit 1) (ec24571_2671_1_36 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec24571_2671_1_347 p)) (ec24571_2671_1_482 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2671_1_215 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec24571_2671_1_36 p)) (ec24571_2671_1_175 p) ec24571_2671_1_89 ec24571_2671_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2671_1_215 p) (ec24571_2671_1_36 p) ec24571_2671_1_70 (nat_lit 1000) (ec24571_2671_1_210 p (nat_lit 1) (ec24571_2671_1_36 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec24571_2671_1_347 p))) (ec24571_2671_1_214 p ec24571_2671_1_10 (ec24571_2671_1_175 p) (ec24571_2671_1_102 p) (ec24571_2671_1_211 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2671_1_175 p) (ec24571_2671_1_36 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec24571_2671_1_166 p))))

private theorem ec24571_2671_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)

private theorem ec24571_2671_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)

private theorem ec24571_2671_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1722184592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1722184592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1722184592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)

private theorem ec24571_2671_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_239 (ec24571_2671_1_519 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)

private theorem ec24571_2671_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24571_2671_1_520 p P)

private theorem ec24571_2671_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_26) ec24571_2671_1_328 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2671_1_26)) (Nat.mul n ec24571_2671_1_328) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_534 p P ec24571_2671_1_26 ec24571_2671_1_328

private theorem ec24571_2671_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_26 ec24571_2671_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2671_1_26) (Nat.mul n ec24571_2671_1_327) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_527 p P ec24571_2671_1_26 ec24571_2671_1_327

private theorem ec24571_2671_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_24 ec24571_2671_1_334 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2671_1_24) (Nat.mul n ec24571_2671_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_527 p P ec24571_2671_1_24 ec24571_2671_1_334

private theorem ec24571_2671_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_24) ec24571_2671_1_331 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2671_1_24)) (Nat.mul n ec24571_2671_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_534 p P ec24571_2671_1_24 ec24571_2671_1_331

private theorem ec24571_2671_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2671_1_85 p).1 (ec24571_2671_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_175 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec24571_2671_1_518 p) (ec24571_2671_1_14 p))

private theorem ec24571_2671_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_139 p) (ec24571_2671_1_158 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2671_1_206 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) ec24571_2671_1_181 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_139 p) (nat_lit 0) ec24571_2671_1_72 (ec24571_2671_1_199 p) (ec24571_2671_1_357 p) (nat_lit 0) ((by decide +kernel)) (ec24571_2671_1_243 p Bool.true Bool.false (ec24571_2671_1_216 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2671_1_195 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_36 p) (nat_lit 0) ec24571_2671_1_87 (ec24571_2671_1_201 p) (ec24571_2671_1_299 p) (ec24571_2671_1_482 p))) (ec24571_2671_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_163 p) (ec24571_2671_1_158 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2671_1_124 p) (ec24571_2671_1_28 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_138 p) (ec24571_2671_1_124 p) (ec24571_2671_1_516 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24571_2671_1_124 p) (ec24571_2671_1_138 p) (ec24571_2671_1_76 p))) (ec24571_2671_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24571_2671_1_158 p) (ec24571_2671_1_163 p) (ec24571_2671_1_125 p)))

private theorem ec24571_2671_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_232 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_221 p) (ec24571_2671_1_232 p) ((ec24571_2671_1_220 p).1 (ec24571_2671_1_545 p)) (ec24571_2671_1_426 p)

private theorem ec24571_2671_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_237 (ec24571_2671_1_517 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_237 ec24571_2671_1_101 (ec24571_2671_1_517 p P) (ec24571_2671_1_524 p P)

private theorem ec24571_2671_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) ec24571_2671_1_165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_262 p) (nat_lit 0) ec24571_2671_1_92 (ec24571_2671_1_356 p) (ec24571_2671_1_461 p) (nat_lit 99) ((by decide +kernel)) (ec24571_2671_1_369 p Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2671_1_353 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_232 p) (nat_lit 0) ec24571_2671_1_59 (ec24571_2671_1_355 p) (ec24571_2671_1_477 p) (ec24571_2671_1_547 p)) (ec24571_2671_1_514 p))

private theorem ec24571_2671_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_235 (ec24571_2671_1_515 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_235 ec24571_2671_1_20 (ec24571_2671_1_515 p P) (ec24571_2671_1_548 p P)

private theorem ec24571_2671_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_235) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_235 ec24571_2671_1_20 (ec24571_2671_1_515 p P) (ec24571_2671_1_548 p P)

private theorem ec24571_2671_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_235) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_235 ec24571_2671_1_20 (ec24571_2671_1_515 p P) (ec24571_2671_1_548 p P)

private theorem ec24571_2671_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_544 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_546 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_544 ec24571_2671_1_546) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_544 ec24571_2671_1_546

private theorem ec24571_2671_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_549 Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1722184592) ec24571_2671_1_239 ec24571_2671_1_549) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_549

private theorem ec24571_2671_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_544 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_546 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_544 ec24571_2671_1_546) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_554 p P Bool.true

private theorem ec24571_2671_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_544 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_544 ec24571_2671_1_546) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_556 p P Bool.false

private theorem ec24571_2671_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_49 ec24571_2671_1_332 → @Eq Real ec24571_2671_1_20 ec24571_2671_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_344 ec24571_2671_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P ec24571_2671_1_20 ec24571_2671_1_49 ec24571_2671_1_344 ec24571_2671_1_332 (ec24571_2671_1_553 p P)

private theorem ec24571_2671_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_233) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_233 (ec24571_2671_1_143 p) (ec24571_2671_1_513 p P) (ec24571_2671_1_551 p P)

private theorem ec24571_2671_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_233) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_233 (ec24571_2671_1_143 p) (ec24571_2671_1_513 p P) (ec24571_2671_1_551 p P)

private theorem ec24571_2671_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_233 (ec24571_2671_1_513 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_233 (ec24571_2671_1_143 p) (ec24571_2671_1_513 p P) (ec24571_2671_1_551 p P)

private theorem ec24571_2671_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_78 p ec24571_2671_1_20) ec24571_2671_1_411 → @Eq Real (ec24571_2671_1_143 p) (ec24571_2671_1_78 p ec24571_2671_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_342 ec24571_2671_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_143 p) (ec24571_2671_1_78 p ec24571_2671_1_20) ec24571_2671_1_342 ec24571_2671_1_411 (ec24571_2671_1_559 p P)

private theorem ec24571_2671_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_229 (ec24571_2671_1_512 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_229 (ec24571_2671_1_180 p) (ec24571_2671_1_512 p P) (ec24571_2671_1_561 p P)

private theorem ec24571_2671_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_229) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_229 (ec24571_2671_1_180 p) (ec24571_2671_1_512 p P) (ec24571_2671_1_561 p P)

private theorem ec24571_2671_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_229) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_229 (ec24571_2671_1_180 p) (ec24571_2671_1_512 p P) (ec24571_2671_1_561 p P)

private theorem ec24571_2671_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_60 p) (ec24571_2671_1_143 p)) ec24571_2671_1_407 → @Eq Real (ec24571_2671_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_60 p) (ec24571_2671_1_143 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_338 ec24571_2671_1_407) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_60 p) (ec24571_2671_1_143 p)) ec24571_2671_1_338 ec24571_2671_1_407 (ec24571_2671_1_565 p P)

private theorem ec24571_2671_1_567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_227 ec24571_2671_1_24 (ec24571_2671_1_511 p P) (ec24571_2671_1_563 p P)

private theorem ec24571_2671_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_227 ec24571_2671_1_24 (ec24571_2671_1_511 p P) (ec24571_2671_1_563 p P)

private theorem ec24571_2671_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_227 (ec24571_2671_1_511 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_227 ec24571_2671_1_24 (ec24571_2671_1_511 p P) (ec24571_2671_1_563 p P)

private theorem ec24571_2671_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2671_1_24) (Nat.mul (nat_lit 2) ec24571_2671_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_539 p P (nat_lit 2) (ec24571_2671_1_567 p P)

private theorem ec24571_2671_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2671_1_24) (Nat.mul (nat_lit 256) ec24571_2671_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_539 p P (nat_lit 256) (ec24571_2671_1_567 p P)

private theorem ec24571_2671_1_572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2671_1_24)) (Nat.mul (nat_lit 3) ec24571_2671_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_540 p P (nat_lit 3) (ec24571_2671_1_568 p P)

private theorem ec24571_2671_1_573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2671_1_24)) (Nat.mul (nat_lit 6) ec24571_2671_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_540 p P (nat_lit 6) (ec24571_2671_1_568 p P)

private theorem ec24571_2671_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_226) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_226 ec24571_2671_1_26 (ec24571_2671_1_510 p P) (ec24571_2671_1_569 p P)

private theorem ec24571_2671_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_226 (ec24571_2671_1_510 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_226 ec24571_2671_1_26 (ec24571_2671_1_510 p P) (ec24571_2671_1_569 p P)

private theorem ec24571_2671_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_226) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_226 ec24571_2671_1_26 (ec24571_2671_1_510 p P) (ec24571_2671_1_569 p P)

private theorem ec24571_2671_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_18 ec24571_2671_1_277 → @Eq Real ec24571_2671_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_337 ec24571_2671_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2671_1_24) ec24571_2671_1_18 ec24571_2671_1_337 ec24571_2671_1_277 (ec24571_2671_1_573 p P)

private theorem ec24571_2671_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_25 ec24571_2671_1_281 → @Eq Real ec24571_2671_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_335 ec24571_2671_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2671_1_24) ec24571_2671_1_25 ec24571_2671_1_335 ec24571_2671_1_281 (ec24571_2671_1_572 p P)

private theorem ec24571_2671_1_579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2671_1_26)) (Nat.mul (nat_lit 3) ec24571_2671_1_328) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_537 p P (nat_lit 3) (ec24571_2671_1_576 p P)

private theorem ec24571_2671_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24571_2671_1_26) (Nat.mul (nat_lit 1) ec24571_2671_1_327) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_538 p P (nat_lit 1) (ec24571_2671_1_574 p P)

private theorem ec24571_2671_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2671_1_26) (Nat.mul (nat_lit 2) ec24571_2671_1_327) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_538 p P (nat_lit 2) (ec24571_2671_1_574 p P)

private theorem ec24571_2671_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2671_1_26)) (Nat.mul (nat_lit 6) ec24571_2671_1_328) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_537 p P (nat_lit 6) (ec24571_2671_1_576 p P)

private theorem ec24571_2671_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_225) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_225 (ec24571_2671_1_172 p) (ec24571_2671_1_509 p P) (ec24571_2671_1_575 p P)

private theorem ec24571_2671_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_225 (ec24571_2671_1_509 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_225 (ec24571_2671_1_172 p) (ec24571_2671_1_509 p P) (ec24571_2671_1_575 p P)

private theorem ec24571_2671_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_225) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_225 (ec24571_2671_1_172 p) (ec24571_2671_1_509 p P) (ec24571_2671_1_575 p P)

private theorem ec24571_2671_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_18) ec24571_2671_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_51 ec24571_2671_1_18)) (Nat.add ec24571_2671_1_333 ec24571_2671_1_276) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_529 p P ec24571_2671_1_51 ec24571_2671_1_18 ec24571_2671_1_333 ec24571_2671_1_276 (ec24571_2671_1_582 p P)

private theorem ec24571_2671_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_25) ec24571_2671_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_47 ec24571_2671_1_25)) (Nat.add ec24571_2671_1_330 ec24571_2671_1_280) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_529 p P ec24571_2671_1_47 ec24571_2671_1_25 ec24571_2671_1_330 ec24571_2671_1_280 (ec24571_2671_1_579 p P)

private theorem ec24571_2671_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_16 ec24571_2671_1_284 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_49 ec24571_2671_1_16) (Nat.add ec24571_2671_1_332 ec24571_2671_1_284) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P ec24571_2671_1_49 ec24571_2671_1_16 ec24571_2671_1_332 ec24571_2671_1_284 (ec24571_2671_1_581 p P)

private theorem ec24571_2671_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_24 ec24571_2671_1_334 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_57 ec24571_2671_1_24) (Nat.add ec24571_2671_1_329 ec24571_2671_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P ec24571_2671_1_57 ec24571_2671_1_24 ec24571_2671_1_329 ec24571_2671_1_334 (ec24571_2671_1_580 p P)

private theorem ec24571_2671_1_590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_180 p) ec24571_2671_1_336 → @Eq Real (ec24571_2671_1_172 p) (ec24571_2671_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_325 ec24571_2671_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_172 p) (ec24571_2671_1_180 p) ec24571_2671_1_325 ec24571_2671_1_336 (ec24571_2671_1_585 p P)

private theorem ec24571_2671_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_224) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_224 ec24571_2671_1_22 (ec24571_2671_1_507 p P) (ec24571_2671_1_584 p P)

private theorem ec24571_2671_1_592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_224) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_224 ec24571_2671_1_22 (ec24571_2671_1_507 p P) (ec24571_2671_1_584 p P)

private theorem ec24571_2671_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_224 (ec24571_2671_1_507 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_224 ec24571_2671_1_22 (ec24571_2671_1_507 p P) (ec24571_2671_1_584 p P)

private theorem ec24571_2671_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_57 ec24571_2671_1_24) ec24571_2671_1_416 → @Eq Real ec24571_2671_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_57 ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_324 ec24571_2671_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P ec24571_2671_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_57 ec24571_2671_1_24) ec24571_2671_1_324 ec24571_2671_1_416 (ec24571_2671_1_591 p P)

private theorem ec24571_2671_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_58 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_222) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_222 (ec24571_2671_1_58 p) (ec24571_2671_1_504 p P) (ec24571_2671_1_593 p P)

private theorem ec24571_2671_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_222 (ec24571_2671_1_504 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_222 (ec24571_2671_1_58 p) (ec24571_2671_1_504 p P) (ec24571_2671_1_593 p P)

private theorem ec24571_2671_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_222) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_222 (ec24571_2671_1_58 p) (ec24571_2671_1_504 p P) (ec24571_2671_1_593 p P)

private theorem ec24571_2671_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_19) ec24571_2671_1_273 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_58 p) ec24571_2671_1_19)) (Nat.add ec24571_2671_1_321 ec24571_2671_1_273) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_529 p P (ec24571_2671_1_58 p) ec24571_2671_1_19 ec24571_2671_1_321 ec24571_2671_1_273 (ec24571_2671_1_597 p P)

private theorem ec24571_2671_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_60 p) ec24571_2671_1_305 → @LE.le Real Real.instLE (ec24571_2671_1_58 p) (ec24571_2671_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_321 ec24571_2671_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_535 p P (ec24571_2671_1_58 p) (ec24571_2671_1_60 p) ec24571_2671_1_321 ec24571_2671_1_305 (ec24571_2671_1_597 p P)

private theorem ec24571_2671_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_22 ec24571_2671_1_323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_58 p) ec24571_2671_1_22) (Nat.add ec24571_2671_1_320 ec24571_2671_1_323) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P (ec24571_2671_1_58 p) ec24571_2671_1_22 ec24571_2671_1_320 ec24571_2671_1_323 (ec24571_2671_1_595 p P)

private theorem ec24571_2671_1_601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_218 (ec24571_2671_1_161 p) (ec24571_2671_1_503 p P) (ec24571_2671_1_596 p P)

private theorem ec24571_2671_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_161 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_218 (ec24571_2671_1_161 p) (ec24571_2671_1_503 p P) (ec24571_2671_1_596 p P)

private theorem ec24571_2671_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_218 (ec24571_2671_1_503 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_218 (ec24571_2671_1_161 p) (ec24571_2671_1_503 p P) (ec24571_2671_1_596 p P)

private theorem ec24571_2671_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_20 ec24571_2671_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_344 ec24571_2671_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_558 p P (ec24571_2671_1_581 p P)

private theorem ec24571_2671_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_344 ec24571_2671_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_604 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec24571_2671_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_172 p) ec24571_2671_1_326 → @Eq Real (ec24571_2671_1_161 p) (ec24571_2671_1_172 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_319 ec24571_2671_1_326) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_161 p) (ec24571_2671_1_172 p) ec24571_2671_1_319 ec24571_2671_1_326 (ec24571_2671_1_602 p P)

private theorem ec24571_2671_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_421) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_421 Bool.false (nat_lit 255) (ec24571_2671_1_605 p P)

private theorem ec24571_2671_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_144 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_213 (ec24571_2671_1_144 p) (ec24571_2671_1_501 p P) (ec24571_2671_1_603 p P)

private theorem ec24571_2671_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_144 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_213 (ec24571_2671_1_144 p) (ec24571_2671_1_501 p P) (ec24571_2671_1_603 p P)

private theorem ec24571_2671_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_213 (ec24571_2671_1_501 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_213 (ec24571_2671_1_144 p) (ec24571_2671_1_501 p P) (ec24571_2671_1_603 p P)

private theorem ec24571_2671_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec24571_2671_1_101 (ec24571_2671_1_58 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_346 ec24571_2671_1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_535 p P ec24571_2671_1_101 (ec24571_2671_1_58 p) ec24571_2671_1_346 ec24571_2671_1_320 (ec24571_2671_1_523 p P ec24571_2671_1_237 ec24571_2671_1_101 (ec24571_2671_1_517 p P) (ec24571_2671_1_524 p P)) (ec24571_2671_1_595 p P)

private theorem ec24571_2671_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_161 p) ec24571_2671_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_144 p) (ec24571_2671_1_161 p)) (Nat.add ec24571_2671_1_317 ec24571_2671_1_318) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P (ec24571_2671_1_144 p) (ec24571_2671_1_161 p) ec24571_2671_1_317 ec24571_2671_1_318 (ec24571_2671_1_608 p P)

private theorem ec24571_2671_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_346 ec24571_2671_1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_611 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec24571_2671_1_81 (ec24571_2671_1_36 p) (ec24571_2671_1_104 p) ec24571_2671_1_479)

private theorem ec24571_2671_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_79 p ec24571_2671_1_22) ec24571_2671_1_409 → @Eq Real (ec24571_2671_1_144 p) (ec24571_2671_1_79 p ec24571_2671_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_316 ec24571_2671_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_144 p) (ec24571_2671_1_79 p ec24571_2671_1_22) ec24571_2671_1_316 ec24571_2671_1_409 (ec24571_2671_1_609 p P)

private theorem ec24571_2671_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_209 (ec24571_2671_1_498 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_209 (ec24571_2671_1_217 p) (ec24571_2671_1_498 p P) (ec24571_2671_1_610 p P)

private theorem ec24571_2671_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_217 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_209 (ec24571_2671_1_217 p) (ec24571_2671_1_498 p P) (ec24571_2671_1_610 p P)

private theorem ec24571_2671_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_217 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_209 (ec24571_2671_1_217 p) (ec24571_2671_1_498 p P) (ec24571_2671_1_610 p P)

private theorem ec24571_2671_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 7565823)) ec24571_2671_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_417 Bool.false (nat_lit 7565823) (ec24571_2671_1_613 p P)

private theorem ec24571_2671_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_217 p))) ec24571_2671_1_315 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_531 p P (ec24571_2671_1_217 p) ec24571_2671_1_315 (ec24571_2671_1_616 p P)

private theorem ec24571_2671_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_144 p) (ec24571_2671_1_161 p)) ec24571_2671_1_405 → @Eq Real (ec24571_2671_1_217 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_144 p) (ec24571_2671_1_161 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_314 ec24571_2671_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_217 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_144 p) (ec24571_2671_1_161 p)) ec24571_2671_1_314 ec24571_2671_1_405 (ec24571_2671_1_617 p P)

private theorem ec24571_2671_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_172 p) (ec24571_2671_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_325 ec24571_2671_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_590 p P (ec24571_2671_1_564 p P)

private theorem ec24571_2671_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_223 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_207 (ec24571_2671_1_223 p) (ec24571_2671_1_497 p P) (ec24571_2671_1_615 p P)

private theorem ec24571_2671_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_207 (ec24571_2671_1_497 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_207 (ec24571_2671_1_223 p) (ec24571_2671_1_497 p P) (ec24571_2671_1_615 p P)

private theorem ec24571_2671_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_223 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_207 (ec24571_2671_1_223 p) (ec24571_2671_1_497 p P) (ec24571_2671_1_615 p P)

private theorem ec24571_2671_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_325 ec24571_2671_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_621 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24571_2671_1_163 p) (ec24571_2671_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec24571_2671_1_28 p) (ec24571_2671_1_124 p) (ec24571_2671_1_138 p) (ec24571_2671_1_163 p) (ec24571_2671_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec24571_2671_1_112 p (ec24571_2671_1_124 p)) (ec24571_2671_1_163 p) (ec24571_2671_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24571_2671_1_28 p) (ec24571_2671_1_124 p) (ec24571_2671_1_127 p) (ec24571_2671_1_167 p) (ec24571_2671_1_193 p) (ec24571_2671_1_41 p) (ec24571_2671_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec24571_2671_1_28 p) ec24571_2671_1_45 (ec24571_2671_1_167 p) (ec24571_2671_1_167 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec24571_2671_1_167 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24571_2671_1_124 p) (ec24571_2671_1_28 p) (ec24571_2671_1_167 p) (ec24571_2671_1_127 p) (ec24571_2671_1_193 p) (ec24571_2671_1_126 p) (ec24571_2671_1_41 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec24571_2671_1_28 p) (ec24571_2671_1_167 p) ec24571_2671_1_45 (ec24571_2671_1_167 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec24571_2671_1_167 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec24571_2671_1_176 p)) (ec24571_2671_1_76 p)))

private theorem ec24571_2671_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_223 p) ec24571_2671_1_313 → @Eq Real (ec24571_2671_1_223 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_217 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_315 ec24571_2671_1_313) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_217 p)) (ec24571_2671_1_223 p) ec24571_2671_1_315 ec24571_2671_1_313 (ec24571_2671_1_619 p P)

private theorem ec24571_2671_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_57 ec24571_2671_1_24) (Nat.add ec24571_2671_1_329 ec24571_2671_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_589 p P (ec24571_2671_1_567 p P)

private theorem ec24571_2671_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_236 p) ec24571_2671_1_263 → @Eq Real (ec24571_2671_1_236 p) (ec24571_2671_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_312 ec24571_2671_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (ec24571_2671_1_223 p) (ec24571_2671_1_236 p) ec24571_2671_1_312 ec24571_2671_1_263 (ec24571_2671_1_622 p P)

private theorem ec24571_2671_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_415) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_415 Bool.false (nat_lit 255) (ec24571_2671_1_625 p P)

private theorem ec24571_2671_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_205 (ec24571_2671_1_63 p) (ec24571_2671_1_496 p P) (ec24571_2671_1_623 p P)

private theorem ec24571_2671_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_63 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_205 (ec24571_2671_1_63 p) (ec24571_2671_1_496 p P) (ec24571_2671_1_623 p P)

private theorem ec24571_2671_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_205 (ec24571_2671_1_496 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_205 (ec24571_2671_1_63 p) (ec24571_2671_1_496 p P) (ec24571_2671_1_623 p P)

private theorem ec24571_2671_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_15 p)) ec24571_2671_1_307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_63 p) (ec24571_2671_1_15 p))) (Nat.add ec24571_2671_1_309 ec24571_2671_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_529 p P (ec24571_2671_1_63 p) (ec24571_2671_1_15 p) ec24571_2671_1_309 ec24571_2671_1_307 (ec24571_2671_1_631 p P)

private theorem ec24571_2671_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_20 ec24571_2671_1_343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_63 p) ec24571_2671_1_20) (Nat.add ec24571_2671_1_310 ec24571_2671_1_343) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P (ec24571_2671_1_63 p) ec24571_2671_1_20 ec24571_2671_1_310 ec24571_2671_1_343 (ec24571_2671_1_630 p P)

private theorem ec24571_2671_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_418 ec24571_2671_1_422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_418 ec24571_2671_1_422 Bool.false Bool.false (ec24571_2671_1_629 p P)

private theorem ec24571_2671_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_15 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_203 (ec24571_2671_1_15 p) (ec24571_2671_1_493 p P) (ec24571_2671_1_632 p P)

private theorem ec24571_2671_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_15 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_203 (ec24571_2671_1_15 p) (ec24571_2671_1_493 p P) (ec24571_2671_1_632 p P)

private theorem ec24571_2671_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_203 (ec24571_2671_1_493 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_203 (ec24571_2671_1_15 p) (ec24571_2671_1_493 p P) (ec24571_2671_1_632 p P)

private theorem ec24571_2671_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2671_1_15 p)) (Nat.mul (nat_lit 4) ec24571_2671_1_308) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_527 p P (ec24571_2671_1_15 p) ec24571_2671_1_308 (nat_lit 4) (ec24571_2671_1_636 p P)

private theorem ec24571_2671_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_60 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_200) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_200 (ec24571_2671_1_60 p) (ec24571_2671_1_491 p P) (ec24571_2671_1_638 p P)

private theorem ec24571_2671_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_200 (ec24571_2671_1_491 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_200 (ec24571_2671_1_60 p) (ec24571_2671_1_491 p P) (ec24571_2671_1_638 p P)

private theorem ec24571_2671_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_200) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_200 (ec24571_2671_1_60 p) (ec24571_2671_1_491 p P) (ec24571_2671_1_638 p P)

private theorem ec24571_2671_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec24571_2671_1_60 p))) (Nat.mul (nat_lit 500) ec24571_2671_1_304) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_534 p P (ec24571_2671_1_60 p) ec24571_2671_1_304 (nat_lit 500) (ec24571_2671_1_640 p P)

private theorem ec24571_2671_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_143 p) ec24571_2671_1_341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_60 p) (ec24571_2671_1_143 p)) (Nat.add ec24571_2671_1_305 ec24571_2671_1_341) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P (ec24571_2671_1_60 p) (ec24571_2671_1_143 p) ec24571_2671_1_305 ec24571_2671_1_341 (ec24571_2671_1_642 p P)

private theorem ec24571_2671_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_188 (ec24571_2671_1_151 p) (ec24571_2671_1_487 p P) (ec24571_2671_1_641 p P)

private theorem ec24571_2671_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_151 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_188 (ec24571_2671_1_151 p) (ec24571_2671_1_487 p P) (ec24571_2671_1_641 p P)

private theorem ec24571_2671_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_188 (ec24571_2671_1_487 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_188 (ec24571_2671_1_151 p) (ec24571_2671_1_487 p P) (ec24571_2671_1_641 p P)

private theorem ec24571_2671_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_151 p) ec24571_2671_1_301 → @Eq Real (ec24571_2671_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec24571_2671_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_306 ec24571_2671_1_301) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec24571_2671_1_60 p)) (ec24571_2671_1_151 p) ec24571_2671_1_306 ec24571_2671_1_301 (ec24571_2671_1_643 p P)

private theorem ec24571_2671_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_150 p) ec24571_2671_1_245 → @Eq Real (ec24571_2671_1_150 p) (ec24571_2671_1_151 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_303 ec24571_2671_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (ec24571_2671_1_151 p) (ec24571_2671_1_150 p) ec24571_2671_1_303 ec24571_2671_1_245 (ec24571_2671_1_646 p P)

private theorem ec24571_2671_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_186 (ec24571_2671_1_486 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_186 (ec24571_2671_1_122 p) (ec24571_2671_1_486 p P) (ec24571_2671_1_647 p P)

private theorem ec24571_2671_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_122 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_186 (ec24571_2671_1_122 p) (ec24571_2671_1_486 p P) (ec24571_2671_1_647 p P)

private theorem ec24571_2671_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_186 (ec24571_2671_1_122 p) (ec24571_2671_1_486 p P) (ec24571_2671_1_647 p P)

private theorem ec24571_2671_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_63 p) ec24571_2671_1_20) (Nat.add ec24571_2671_1_310 ec24571_2671_1_343) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_634 p P (ec24571_2671_1_552 p P)

private theorem ec24571_2671_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec24571_2671_1_122 p))) (Nat.mul (nat_lit 60) ec24571_2671_1_297) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_534 p P (ec24571_2671_1_122 p) ec24571_2671_1_297 (nat_lit 60) (ec24571_2671_1_651 p P)

private theorem ec24571_2671_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_185 (ec24571_2671_1_481 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_185 (ec24571_2671_1_140 p) (ec24571_2671_1_481 p P) (ec24571_2671_1_650 p P)

private theorem ec24571_2671_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_185) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_185 (ec24571_2671_1_140 p) (ec24571_2671_1_481 p P) (ec24571_2671_1_650 p P)

private theorem ec24571_2671_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_185) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_185 (ec24571_2671_1_140 p) (ec24571_2671_1_481 p P) (ec24571_2671_1_650 p P)

private theorem ec24571_2671_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_178 p) ec24571_2671_1_288 → @Eq Real (ec24571_2671_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec24571_2671_1_122 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_298 ec24571_2671_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec24571_2671_1_122 p)) (ec24571_2671_1_178 p) ec24571_2671_1_298 ec24571_2671_1_288 (ec24571_2671_1_654 p P)

private theorem ec24571_2671_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2671_1_15 p)) ec24571_2671_1_311 → @Eq Real (ec24571_2671_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2671_1_15 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_295 ec24571_2671_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2671_1_15 p)) ec24571_2671_1_295 ec24571_2671_1_311 (ec24571_2671_1_656 p P)

private theorem ec24571_2671_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_202 P) ec24571_2671_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_140 p) (ec24571_2671_1_202 P)) (Nat.add ec24571_2671_1_294 ec24571_2671_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_528 p P (ec24571_2671_1_140 p) (ec24571_2671_1_202 P) ec24571_2671_1_294 ec24571_2671_1_291 (ec24571_2671_1_657 p P)

private theorem ec24571_2671_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_184 (ec24571_2671_1_478 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_184 (ec24571_2671_1_234 p P) (ec24571_2671_1_478 p P) (ec24571_2671_1_655 p P)

private theorem ec24571_2671_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_234 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_184 (ec24571_2671_1_234 p P) (ec24571_2671_1_478 p P) (ec24571_2671_1_655 p P)

private theorem ec24571_2671_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_234 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_184 (ec24571_2671_1_234 p P) (ec24571_2671_1_478 p P) (ec24571_2671_1_655 p P)

private theorem ec24571_2671_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_161 p) (ec24571_2671_1_172 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_319 ec24571_2671_1_326) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_606 p P (ec24571_2671_1_583 p P)

private theorem ec24571_2671_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_319 ec24571_2671_1_326) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_664 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24571_2671_1_158 p) (ec24571_2671_1_163 p) (ec24571_2671_1_125 p))

private theorem ec24571_2671_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_58 p) ec24571_2671_1_22) (Nat.add ec24571_2671_1_320 ec24571_2671_1_323) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_600 p P (ec24571_2671_1_592 p P)

private theorem ec24571_2671_1_667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_140 p) (ec24571_2671_1_202 P)) ec24571_2671_1_377 → @Eq Real (ec24571_2671_1_234 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_140 p) (ec24571_2671_1_202 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_293 ec24571_2671_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P (ec24571_2671_1_234 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_140 p) (ec24571_2671_1_202 P)) ec24571_2671_1_293 ec24571_2671_1_377 (ec24571_2671_1_663 p P)

private theorem ec24571_2671_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_177 (ec24571_2671_1_474 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_177 (ec24571_2671_1_202 P) (ec24571_2671_1_474 p P) (ec24571_2671_1_661 p P)

private theorem ec24571_2671_1_669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_177 (ec24571_2671_1_202 P) (ec24571_2671_1_474 p P) (ec24571_2671_1_661 p P)

private theorem ec24571_2671_1_670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_202 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_177 (ec24571_2671_1_202 P) (ec24571_2671_1_474 p P) (ec24571_2671_1_661 p P)

private theorem ec24571_2671_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_410) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_410 Bool.false (nat_lit 255) (ec24571_2671_1_665 p P)

private theorem ec24571_2671_1_672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_60 p) (ec24571_2671_1_143 p)) (Nat.add ec24571_2671_1_305 ec24571_2671_1_341) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_644 p P (ec24571_2671_1_560 p P)

private theorem ec24571_2671_1_673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_171 (ec24571_2671_1_178 p) (ec24571_2671_1_471 p P) (ec24571_2671_1_668 p P)

private theorem ec24571_2671_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_171 (ec24571_2671_1_471 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_171 (ec24571_2671_1_178 p) (ec24571_2671_1_471 p P) (ec24571_2671_1_668 p P)

private theorem ec24571_2671_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_171 (ec24571_2671_1_178 p) (ec24571_2671_1_471 p P) (ec24571_2671_1_668 p P)

private theorem ec24571_2671_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_202 P)) ec24571_2671_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_178 p) (ec24571_2671_1_202 P))) (Nat.add ec24571_2671_1_289 ec24571_2671_1_290) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_529 p P (ec24571_2671_1_178 p) (ec24571_2671_1_202 P) ec24571_2671_1_289 ec24571_2671_1_290 (ec24571_2671_1_675 p P)

private theorem ec24571_2671_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_253 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_164 (ec24571_2671_1_253 p P) (ec24571_2671_1_460 p) (ec24571_2671_1_674 p P)

private theorem ec24571_2671_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_164 (ec24571_2671_1_460 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_164 (ec24571_2671_1_253 p P) (ec24571_2671_1_460 p) (ec24571_2671_1_674 p P)

private theorem ec24571_2671_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_253 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_164 (ec24571_2671_1_253 p P) (ec24571_2671_1_460 p) (ec24571_2671_1_674 p P)

private theorem ec24571_2671_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_82 ec24571_2671_1_254 → @LE.le Real Real.instLE (ec24571_2671_1_253 p P) ec24571_2671_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_286 ec24571_2671_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_535 p P (ec24571_2671_1_253 p P) ec24571_2671_1_82 ec24571_2671_1_286 ec24571_2671_1_254 (ec24571_2671_1_679 p P)

private theorem ec24571_2671_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_160 ec24571_2671_1_16 (ec24571_2671_1_458 p) (ec24571_2671_1_678 p P)

private theorem ec24571_2671_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_160 (ec24571_2671_1_458 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_160 ec24571_2671_1_16 (ec24571_2671_1_458 p) (ec24571_2671_1_678 p P)

private theorem ec24571_2671_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_160 ec24571_2671_1_16 (ec24571_2671_1_458 p) (ec24571_2671_1_678 p P)

private theorem ec24571_2671_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_143 p) (ec24571_2671_1_78 p ec24571_2671_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_342 ec24571_2671_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_562 p P (ec24571_2671_1_653 p P)

private theorem ec24571_2671_1_685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_342 ec24571_2671_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_684 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2671_1_138 p) (ec24571_2671_1_34 p) Bool.false (nat_lit 4) (nat_lit 1) (ec24571_2671_1_148 p) ((by decide +kernel))).1 (ec24571_2671_1_492 p))

private theorem ec24571_2671_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2671_1_24) ec24571_2671_1_339 → @Eq Real ec24571_2671_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_285 ec24571_2671_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P ec24571_2671_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2671_1_24) ec24571_2671_1_285 ec24571_2671_1_339 (ec24571_2671_1_681 p P)

private theorem ec24571_2671_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_156 ec24571_2671_1_21 (ec24571_2671_1_454 p) (ec24571_2671_1_682 p P)

private theorem ec24571_2671_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_156 ec24571_2671_1_21 (ec24571_2671_1_454 p) (ec24571_2671_1_682 p P)

private theorem ec24571_2671_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_156 (ec24571_2671_1_454 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_156 ec24571_2671_1_21 (ec24571_2671_1_454 p) (ec24571_2671_1_682 p P)

private theorem ec24571_2671_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_144 p) (ec24571_2671_1_161 p)) (Nat.add ec24571_2671_1_317 ec24571_2671_1_318) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_612 p P (ec24571_2671_1_601 p P)

private theorem ec24571_2671_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_449) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_449 Bool.false (nat_lit 255) (ec24571_2671_1_685 p P)

private theorem ec24571_2671_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_21)) ec24571_2671_1_283 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_531 p P ec24571_2671_1_21 ec24571_2671_1_283 (ec24571_2671_1_687 p P)

private theorem ec24571_2671_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_49 ec24571_2671_1_16) ec24571_2671_1_396 → @Eq Real ec24571_2671_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_49 ec24571_2671_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_282 ec24571_2671_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P ec24571_2671_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_49 ec24571_2671_1_16) ec24571_2671_1_282 ec24571_2671_1_396 (ec24571_2671_1_688 p P)

private theorem ec24571_2671_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_147 ec24571_2671_1_25 (ec24571_2671_1_448 p) (ec24571_2671_1_689 p P)

private theorem ec24571_2671_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_147 (ec24571_2671_1_448 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_147 ec24571_2671_1_25 (ec24571_2671_1_448 p) (ec24571_2671_1_689 p P)

private theorem ec24571_2671_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_147 ec24571_2671_1_25 (ec24571_2671_1_448 p) (ec24571_2671_1_689 p P)

private theorem ec24571_2671_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_57 ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_324 ec24571_2671_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_594 p P (ec24571_2671_1_627 p P)

private theorem ec24571_2671_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_324 ec24571_2671_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_697 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2671_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_23 ec24571_2671_1_274 → @Eq Real ec24571_2671_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_283 ec24571_2671_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_21) ec24571_2671_1_23 ec24571_2671_1_283 ec24571_2671_1_274 (ec24571_2671_1_692 p P)

private theorem ec24571_2671_1_700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_451 ec24571_2671_1_476) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_451 ec24571_2671_1_476 Bool.false Bool.false (ec24571_2671_1_691 p P)

private theorem ec24571_2671_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_141 (ec24571_2671_1_441 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_141 ec24571_2671_1_18 (ec24571_2671_1_441 p) (ec24571_2671_1_695 p P)

private theorem ec24571_2671_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_141 ec24571_2671_1_18 (ec24571_2671_1_441 p) (ec24571_2671_1_695 p P)

private theorem ec24571_2671_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_141 ec24571_2671_1_18 (ec24571_2671_1_441 p) (ec24571_2671_1_695 p P)

private theorem ec24571_2671_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_450) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_450 Bool.false (nat_lit 255) (ec24571_2671_1_698 p P)

private theorem ec24571_2671_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_136 (ec24571_2671_1_438 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_136 ec24571_2671_1_23 (ec24571_2671_1_438 p) (ec24571_2671_1_701 p P)

private theorem ec24571_2671_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_136) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_136 ec24571_2671_1_23 (ec24571_2671_1_438 p) (ec24571_2671_1_701 p P)

private theorem ec24571_2671_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_136) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_136 ec24571_2671_1_23 (ec24571_2671_1_438 p) (ec24571_2671_1_701 p P)

private theorem ec24571_2671_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_452 ec24571_2671_1_457) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_452 ec24571_2671_1_457 Bool.false Bool.false (ec24571_2671_1_704 p P)

private theorem ec24571_2671_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_123 ec24571_2671_1_19 (ec24571_2671_1_433 p) (ec24571_2671_1_705 p P)

private theorem ec24571_2671_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_123 (ec24571_2671_1_433 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_123 ec24571_2671_1_19 (ec24571_2671_1_433 p) (ec24571_2671_1_705 p P)

private theorem ec24571_2671_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_123 ec24571_2671_1_19 (ec24571_2671_1_433 p) (ec24571_2671_1_705 p P)

private theorem ec24571_2671_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_120 ec24571_2671_1_17 (ec24571_2671_1_425 p) (ec24571_2671_1_710 p P)

private theorem ec24571_2671_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_120 (ec24571_2671_1_425 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_120 ec24571_2671_1_17 (ec24571_2671_1_425 p) (ec24571_2671_1_710 p P)

private theorem ec24571_2671_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_120 ec24571_2671_1_17 (ec24571_2671_1_425 p) (ec24571_2671_1_710 p P)

private theorem ec24571_2671_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_60 p) (ec24571_2671_1_143 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_338 ec24571_2671_1_407) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_566 p P (ec24571_2671_1_672 p P)

private theorem ec24571_2671_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec24571_2671_1_58 p) (ec24571_2671_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_321 ec24571_2671_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_599 p P (ec24571_2671_1_642 p P)

private theorem ec24571_2671_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_418 ec24571_2671_1_422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_635 p P (ec24571_2671_1_607 p P)

private theorem ec24571_2671_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_101 ec24571_2671_1_345 → @Eq Real ec24571_2671_1_101 ec24571_2671_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_269 ec24571_2671_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P ec24571_2671_1_17 ec24571_2671_1_101 ec24571_2671_1_269 ec24571_2671_1_345 (ec24571_2671_1_712 p P)

private theorem ec24571_2671_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_116 ec24571_2671_1_142 (ec24571_2671_1_414 p) (ec24571_2671_1_713 p P)

private theorem ec24571_2671_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_116 (ec24571_2671_1_414 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_116 ec24571_2671_1_142 (ec24571_2671_1_414 p) (ec24571_2671_1_713 p P)

private theorem ec24571_2671_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_116 ec24571_2671_1_142 (ec24571_2671_1_414 p) (ec24571_2671_1_713 p P)

private theorem ec24571_2671_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_321 ec24571_2671_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_716 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24571_2671_1_36 p) (ec24571_2671_1_28 p) (ec24571_2671_1_74 p) (ec24571_2671_1_482 p))

private theorem ec24571_2671_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_338 ec24571_2671_1_407) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_715 p P ((ec24571_2671_1_159 p).2.2.2.2.2.2.2.2.2.2.1 ((ec24571_2671_1_159 p).1 (ec24571_2671_1_484 p) (ec24571_2671_1_516 p)))

private theorem ec24571_2671_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2671_1_142)) (Nat.mul (nat_lit 594) ec24571_2671_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_534 p P ec24571_2671_1_142 ec24571_2671_1_267 (nat_lit 594) (ec24571_2671_1_721 p P)

private theorem ec24571_2671_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_26 ec24571_2671_1_327 → @Eq Real ec24571_2671_1_26 ec24571_2671_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_267 ec24571_2671_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P ec24571_2671_1_142 ec24571_2671_1_26 ec24571_2671_1_267 ec24571_2671_1_327 (ec24571_2671_1_721 p P)

private theorem ec24571_2671_1_726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_105 (ec24571_2671_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_105 (ec24571_2671_1_236 p) (ec24571_2671_1_363 p) (ec24571_2671_1_720 p P)

private theorem ec24571_2671_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_236 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_105 (ec24571_2671_1_236 p) (ec24571_2671_1_363 p) (ec24571_2671_1_720 p P)

private theorem ec24571_2671_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_236 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_105 (ec24571_2671_1_236 p) (ec24571_2671_1_363 p) (ec24571_2671_1_720 p P)

private theorem ec24571_2671_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 7551743)) ec24571_2671_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_401 Bool.false (nat_lit 7551743) (ec24571_2671_1_722 p P)

private theorem ec24571_2671_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_223 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_217 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_315 ec24571_2671_1_313) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_626 p P (ec24571_2671_1_624 p P)

private theorem ec24571_2671_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_315 ec24571_2671_1_313) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_730 p P (ec24571_2671_1_219 p).1

private theorem ec24571_2671_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_446) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_446 Bool.false (nat_lit 255) (ec24571_2671_1_723 p P)

private theorem ec24571_2671_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_485 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_467 ec24571_2671_1_485) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_467 ec24571_2671_1_485 Bool.false Bool.false (ec24571_2671_1_717 p P)

private theorem ec24571_2671_1_734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2671_1_24) ec24571_2671_1_340 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2671_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_270 ec24571_2671_1_340) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_535 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2671_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2671_1_24) ec24571_2671_1_270 ec24571_2671_1_340 (ec24571_2671_1_724 p P)

private theorem ec24571_2671_1_735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_90 (ec24571_2671_1_279 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_90 (ec24571_2671_1_265 p) (ec24571_2671_1_279 p) (ec24571_2671_1_726 p P)

private theorem ec24571_2671_1_736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_90 (ec24571_2671_1_265 p) (ec24571_2671_1_279 p) (ec24571_2671_1_726 p P)

private theorem ec24571_2671_1_737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_90 (ec24571_2671_1_265 p) (ec24571_2671_1_279 p) (ec24571_2671_1_726 p P)

private theorem ec24571_2671_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_23) ec24571_2671_1_275 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_236 p) ec24571_2671_1_23)) (Nat.add ec24571_2671_1_264 ec24571_2671_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_529 p P (ec24571_2671_1_236 p) ec24571_2671_1_23 ec24571_2671_1_264 ec24571_2671_1_275 (ec24571_2671_1_728 p P)

private theorem ec24571_2671_1_739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_402) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_402 Bool.false (nat_lit 255) (ec24571_2671_1_731 p P)

private theorem ec24571_2671_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_470 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_403 ec24571_2671_1_470) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_403 ec24571_2671_1_470 Bool.false Bool.false (ec24571_2671_1_729 p P)

private theorem ec24571_2671_1_741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_447 ec24571_2671_1_360) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_447 ec24571_2671_1_360 Bool.false Bool.false (ec24571_2671_1_732 p P)

private theorem ec24571_2671_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_101 ec24571_2671_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_269 ec24571_2671_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_718 p P (ec24571_2671_1_522 p P ec24571_2671_1_237 ec24571_2671_1_101 (ec24571_2671_1_517 p P) (ec24571_2671_1_524 p P))

private theorem ec24571_2671_1_743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_269 ec24571_2671_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_742 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec24571_2671_1_81 Bool.false (nat_lit 1000000) (nat_lit 1) ec24571_2671_1_50)

private theorem ec24571_2671_1_744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_66) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_66 ec24571_2671_1_82 (ec24571_2671_1_248 p) (ec24571_2671_1_735 p P)

private theorem ec24571_2671_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_66 (ec24571_2671_1_248 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_66 ec24571_2671_1_82 (ec24571_2671_1_248 p) (ec24571_2671_1_735 p P)

private theorem ec24571_2671_1_746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_66) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_66 ec24571_2671_1_82 (ec24571_2671_1_248 p) (ec24571_2671_1_735 p P)

private theorem ec24571_2671_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_234 p P) ec24571_2671_1_292 → @LT.lt Real Real.instLT (ec24571_2671_1_265 p) (ec24571_2671_1_234 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_259 ec24571_2671_1_292) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_530 p P (ec24571_2671_1_265 p) (ec24571_2671_1_234 p P) ec24571_2671_1_259 ec24571_2671_1_292 (ec24571_2671_1_737 p P)

private theorem ec24571_2671_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_404 ec24571_2671_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_404 ec24571_2671_1_413 Bool.false Bool.false (ec24571_2671_1_739 p P)

private theorem ec24571_2671_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 7565823)) ec24571_2671_1_391) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_391 Bool.false (nat_lit 7565823) (ec24571_2671_1_743 p P)

private theorem ec24571_2671_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_179 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_30 (ec24571_2671_1_179 p) (ec24571_2671_1_187 p) (ec24571_2671_1_745 p P)

private theorem ec24571_2671_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_179 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_30 (ec24571_2671_1_179 p) (ec24571_2671_1_187 p) (ec24571_2671_1_745 p P)

private theorem ec24571_2671_1_752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_30 (ec24571_2671_1_187 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_30 (ec24571_2671_1_179 p) (ec24571_2671_1_187 p) (ec24571_2671_1_745 p P)

private theorem ec24571_2671_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq Real ec24571_2671_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_255 (nat_lit 0)) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_525 p P ec24571_2671_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_255 (nat_lit 0) (ec24571_2671_1_744 p P)

private theorem ec24571_2671_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_285 ec24571_2671_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_686 p P (ec24571_2671_1_570 p P)

private theorem ec24571_2671_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_285 ec24571_2671_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_754 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2671_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_255 (nat_lit 0)) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_753 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2671_1_520 p P))

private theorem ec24571_2671_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_255 (nat_lit 0)) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_756 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

private theorem ec24571_2671_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 ec24571_2671_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P ec24571_2671_1_13 ec24571_2671_1_45 (ec24571_2671_1_162 p) (ec24571_2671_1_752 p P)

private theorem ec24571_2671_1_759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P) ec24571_2671_1_13 (ec24571_2671_1_162 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_521 p P ec24571_2671_1_13 ec24571_2671_1_45 (ec24571_2671_1_162 p) (ec24571_2671_1_752 p P)

private theorem ec24571_2671_1_760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) ec24571_2671_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 ec24571_2671_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P ec24571_2671_1_13 ec24571_2671_1_45 (ec24571_2671_1_162 p) (ec24571_2671_1_752 p P)

private theorem ec24571_2671_1_761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_15 p) ec24571_2671_1_308 → @LE.le Real Real.instLE (ec24571_2671_1_179 p) (ec24571_2671_1_15 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_252 ec24571_2671_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_535 p P (ec24571_2671_1_179 p) (ec24571_2671_1_15 p) ec24571_2671_1_252 ec24571_2671_1_308 (ec24571_2671_1_750 p P)

private theorem ec24571_2671_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_473 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_394 ec24571_2671_1_473) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_394 ec24571_2671_1_473 Bool.false Bool.false (ec24571_2671_1_749 p P)

private theorem ec24571_2671_1_763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_399 Bool.false (nat_lit 255) (ec24571_2671_1_755 p P)

private theorem ec24571_2671_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_63 p) (ec24571_2671_1_15 p))) (Nat.add ec24571_2671_1_309 ec24571_2671_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_633 p P (ec24571_2671_1_637 p P)

private theorem ec24571_2671_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (ec24571_2671_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2671_1_239 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_522 p P (nat_lit 1) (ec24571_2671_1_150 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1722184592)) (ec24571_2671_1_759 p P)

private theorem ec24571_2671_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1722184592) ec24571_2671_1_239 (ec24571_2671_1_519 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2671_1_150 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2671_1_239 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_523 p P (nat_lit 1) (ec24571_2671_1_150 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1722184592)) (ec24571_2671_1_759 p P)

private theorem ec24571_2671_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_49 ec24571_2671_1_16) (Nat.add ec24571_2671_1_332 ec24571_2671_1_284) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_588 p P (ec24571_2671_1_683 p P)

private theorem ec24571_2671_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_258 Bool.false (nat_lit 255) (ec24571_2671_1_757 p P)

private theorem ec24571_2671_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_142 ec24571_2671_1_268 → @Eq Real ec24571_2671_1_142 ec24571_2671_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_247 ec24571_2671_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P ec24571_2671_1_45 ec24571_2671_1_142 ec24571_2671_1_247 ec24571_2671_1_268 (ec24571_2671_1_758 p P)

private theorem ec24571_2671_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_400 ec24571_2671_1_420) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_400 ec24571_2671_1_420 Bool.false Bool.false (ec24571_2671_1_763 p P)

private theorem ec24571_2671_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_335 ec24571_2671_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_578 p P (ec24571_2671_1_694 p P)

private theorem ec24571_2671_1_772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_335 ec24571_2671_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_771 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2671_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add (nat_lit 0) ec24571_2671_1_246) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_530 p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2671_1_45 (nat_lit 0) ec24571_2671_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2671_1_520 p P)) (ec24571_2671_1_760 p P)

private theorem ec24571_2671_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add (nat_lit 0) ec24571_2671_1_246) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_773 p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec24571_2671_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_122 p) ec24571_2671_1_296 → @Eq Real (ec24571_2671_1_122 p) (ec24571_2671_1_78 p (ec24571_2671_1_15 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_397 ec24571_2671_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (ec24571_2671_1_78 p (ec24571_2671_1_15 p)) (ec24571_2671_1_122 p) ec24571_2671_1_397 ec24571_2671_1_296 (ec24571_2671_1_764 p P)

private theorem ec24571_2671_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_63 p) ec24571_2671_1_310 → @LE.le Real Real.instLE (ec24571_2671_1_150 p) (ec24571_2671_1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_244 ec24571_2671_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_535 p P (ec24571_2671_1_150 p) (ec24571_2671_1_63 p) ec24571_2671_1_244 ec24571_2671_1_310 (ec24571_2671_1_766 p P)

private theorem ec24571_2671_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_266 ec24571_2671_1_351) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_266 ec24571_2671_1_351 Bool.false Bool.false (ec24571_2671_1_768 p P)

private theorem ec24571_2671_1_778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 14335)) ec24571_2671_1_393) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_393 Bool.false (nat_lit 14335) (ec24571_2671_1_772 p P)

private theorem ec24571_2671_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_337 ec24571_2671_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_577 p P (ec24571_2671_1_703 p P)

private theorem ec24571_2671_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_337 ec24571_2671_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_779 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2671_1_781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 150865137)) ec24571_2671_1_251) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_251 Bool.true (nat_lit 150865137) (ec24571_2671_1_774 p P)

private theorem ec24571_2671_1_782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_47 ec24571_2671_1_25)) (Nat.add ec24571_2671_1_330 ec24571_2671_1_280) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_587 p P (ec24571_2671_1_696 p P)

private theorem ec24571_2671_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_144 p) (ec24571_2671_1_79 p ec24571_2671_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_316 ec24571_2671_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_614 p P (ec24571_2671_1_666 p P)

private theorem ec24571_2671_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 7565823)) ec24571_2671_1_390) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_390 Bool.false (nat_lit 7565823) (ec24571_2671_1_780 p P)

private theorem ec24571_2671_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_398 ec24571_2671_1_437) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_398 ec24571_2671_1_437 Bool.false Bool.false (ec24571_2671_1_778 p P)

private theorem ec24571_2671_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_316 ec24571_2671_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_783 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2671_1_139 p) (ec24571_2671_1_36 p) Bool.false (nat_lit 10) (nat_lit 1) (ec24571_2671_1_133 p) ((by decide +kernel))).1 (ec24571_2671_1_482 p))

private theorem ec24571_2671_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_19 ec24571_2671_1_272 → @Eq Real ec24571_2671_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_47 ec24571_2671_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_389 ec24571_2671_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_47 ec24571_2671_1_25) ec24571_2671_1_19 ec24571_2671_1_389 ec24571_2671_1_272 (ec24571_2671_1_782 p P)

private theorem ec24571_2671_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_51 ec24571_2671_1_18)) (Nat.add ec24571_2671_1_333 ec24571_2671_1_276) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_586 p P (ec24571_2671_1_702 p P)

private theorem ec24571_2671_1_789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_444 Bool.false (nat_lit 255) (ec24571_2671_1_786 p P)

private theorem ec24571_2671_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) ec24571_2671_1_17 ec24571_2671_1_271 → @Eq Real ec24571_2671_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_51 ec24571_2671_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_387 ec24571_2671_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_51 ec24571_2671_1_18) ec24571_2671_1_17 ec24571_2671_1_387 ec24571_2671_1_271 (ec24571_2671_1_788 p P)

private theorem ec24571_2671_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec24571_2671_1_60 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_306 ec24571_2671_1_301) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_648 p P (ec24571_2671_1_645 p P)

private theorem ec24571_2671_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_306 ec24571_2671_1_301) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_791 p P (ec24571_2671_1_121 p).2.1

private theorem ec24571_2671_1_793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_26 ec24571_2671_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_267 ec24571_2671_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_725 p P (ec24571_2671_1_574 p P)

private theorem ec24571_2671_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_267 ec24571_2671_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_793 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec24571_2671_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2671_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2671_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_270 ec24571_2671_1_340) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_734 p P (ec24571_2671_1_571 p P)

private theorem ec24571_2671_1_796 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_270 ec24571_2671_1_340) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_795 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec24571_2671_1_797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 15103)) ec24571_2671_1_386) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_386 Bool.false (nat_lit 15103) (ec24571_2671_1_792 p P)

private theorem ec24571_2671_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2671_1_15 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_295 ec24571_2671_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_659 p P (ec24571_2671_1_639 p P)

private theorem ec24571_2671_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 45436671)) ec24571_2671_1_381) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_381 Bool.false (nat_lit 45436671) (ec24571_2671_1_794 p P)

private theorem ec24571_2671_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_295 ec24571_2671_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_798 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2671_1_39 ((by decide +kernel))).2.2.1

private theorem ec24571_2671_1_801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 177488)) ec24571_2671_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_383 Bool.false (nat_lit 177488) (ec24571_2671_1_796 p P)

private theorem ec24571_2671_1_802 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_456 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_392 ec24571_2671_1_456) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_392 ec24571_2671_1_456 Bool.false Bool.false (ec24571_2671_1_797 p P)

private theorem ec24571_2671_1_803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_384) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_384 Bool.false (nat_lit 255) (ec24571_2671_1_800 p P)

private theorem ec24571_2671_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_382 ec24571_2671_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_382 ec24571_2671_1_385 Bool.false Bool.false (ec24571_2671_1_799 p P)

private theorem ec24571_2671_1_805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_58 p) ec24571_2671_1_19)) (Nat.add ec24571_2671_1_321 ec24571_2671_1_273) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_598 p P (ec24571_2671_1_709 p P)

private theorem ec24571_2671_1_806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_217 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_144 p) (ec24571_2671_1_161 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_314 ec24571_2671_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_620 p P (ec24571_2671_1_690 p P)

private theorem ec24571_2671_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_179 p) ec24571_2671_1_250 → @Eq Real (ec24571_2671_1_179 p) (ec24571_2671_1_79 p ec24571_2671_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_379 ec24571_2671_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (ec24571_2671_1_79 p ec24571_2671_1_19) (ec24571_2671_1_179 p) ec24571_2671_1_379 ec24571_2671_1_250 (ec24571_2671_1_805 p P)

private theorem ec24571_2671_1_808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_314 ec24571_2671_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_806 p P ((ec24571_2671_1_208 p).2.2.2.2.2.2.1 (ec24571_2671_1_545 p))

private theorem ec24571_2671_1_809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_442) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_442 Bool.false (nat_lit 255) (ec24571_2671_1_808 p P)

private theorem ec24571_2671_1_810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_140 p) (ec24571_2671_1_202 P)) (Nat.add ec24571_2671_1_294 ec24571_2671_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_660 p P (ec24571_2671_1_670 p P)

private theorem ec24571_2671_1_811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_443 ec24571_2671_1_412) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_443 ec24571_2671_1_412 Bool.false Bool.false (ec24571_2671_1_809 p P)

private theorem ec24571_2671_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec24571_2671_1_122 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_298 ec24571_2671_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_658 p P (ec24571_2671_1_673 p P)

private theorem ec24571_2671_1_813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_298 ec24571_2671_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_812 p P (ec24571_2671_1_154 p).2.1

private theorem ec24571_2671_1_814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_378 Bool.false (nat_lit 255) (ec24571_2671_1_813 p P)

private theorem ec24571_2671_1_815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_178 p) (ec24571_2671_1_202 P))) (Nat.add ec24571_2671_1_289 ec24571_2671_1_290) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_676 p P (ec24571_2671_1_669 p P)

private theorem ec24571_2671_1_816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_236 p) (ec24571_2671_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_312 ec24571_2671_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_628 p P (ec24571_2671_1_727 p P)

private theorem ec24571_2671_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_312 ec24571_2671_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_816 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24571_2671_1_232 p) (ec24571_2671_1_221 p) (ec24571_2671_1_362 p))

private theorem ec24571_2671_1_818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_253 p P) ec24571_2671_1_287 → @Eq Real (ec24571_2671_1_253 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_178 p) (ec24571_2671_1_202 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_376 ec24571_2671_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_178 p) (ec24571_2671_1_202 P)) (ec24571_2671_1_253 p P) ec24571_2671_1_376 ec24571_2671_1_287 (ec24571_2671_1_815 p P)

private theorem ec24571_2671_1_819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_374) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_374 Bool.false (nat_lit 255) (ec24571_2671_1_817 p P)

private theorem ec24571_2671_1_820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_375 ec24571_2671_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_375 ec24571_2671_1_388 Bool.false Bool.false (ec24571_2671_1_819 p P)

private theorem ec24571_2671_1_821 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_400 ec24571_2671_1_420) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_770 p P (ec24571_2671_1_618 p P)

private theorem ec24571_2671_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_465 ec24571_2671_1_480) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_465 ec24571_2671_1_480 Bool.false Bool.false (ec24571_2671_1_821 p P)

private theorem ec24571_2671_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec24571_2671_1_179 p) (ec24571_2671_1_15 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_252 ec24571_2671_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_761 p P (ec24571_2671_1_636 p P)

private theorem ec24571_2671_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec24571_2671_1_150 p) (ec24571_2671_1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_244 ec24571_2671_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_776 p P (ec24571_2671_1_630 p P)

private theorem ec24571_2671_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_252 ec24571_2671_1_308) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_823 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24571_2671_1_175 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec24571_2671_1_14 p) (ec24571_2671_1_518 p))

private theorem ec24571_2671_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_244 ec24571_2671_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_824 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24571_2671_1_146 p) (ec24571_2671_1_34 p) (ec24571_2671_1_157 p) (ec24571_2671_1_489 p))

private theorem ec24571_2671_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 14335)) ec24571_2671_1_371) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_371 Bool.false (nat_lit 14335) (ec24571_2671_1_825 p P)

private theorem ec24571_2671_1_828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 15103)) ec24571_2671_1_370) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_370 Bool.false (nat_lit 15103) (ec24571_2671_1_826 p P)

private theorem ec24571_2671_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_373 ec24571_2671_1_445) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_373 ec24571_2671_1_445 Bool.false Bool.false (ec24571_2671_1_827 p P)

private theorem ec24571_2671_1_830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_150 p) (ec24571_2671_1_151 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_303 ec24571_2671_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_649 p P (ec24571_2671_1_765 p P)

private theorem ec24571_2671_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_303 ec24571_2671_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_830 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24571_2671_1_146 p) (ec24571_2671_1_145 p) (ec24571_2671_1_75 p))

private theorem ec24571_2671_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec24571_2671_1_265 p) (ec24571_2671_1_234 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_259 ec24571_2671_1_292) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_747 p P (ec24571_2671_1_662 p P)

private theorem ec24571_2671_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 15103)) ec24571_2671_1_361) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_361 Bool.false (nat_lit 15103) (ec24571_2671_1_831 p P)

private theorem ec24571_2671_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_122 p) (ec24571_2671_1_78 p (ec24571_2671_1_15 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_397 ec24571_2671_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_775 p P (ec24571_2671_1_652 p P)

private theorem ec24571_2671_1_835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2671_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_283 ec24571_2671_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_699 p P (ec24571_2671_1_706 p P)

private theorem ec24571_2671_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_283 ec24571_2671_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_835 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 100))

private theorem ec24571_2671_1_837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_404 ec24571_2671_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_748 p P (ec24571_2671_1_671 p P)

private theorem ec24571_2671_1_838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_366 ec24571_2671_1_380) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_366 ec24571_2671_1_380 Bool.false Bool.false (ec24571_2671_1_833 p P)

private theorem ec24571_2671_1_839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_364) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_364 Bool.false (nat_lit 255) (ec24571_2671_1_836 p P)

private theorem ec24571_2671_1_840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_397 ec24571_2671_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_834 p P ((ec24571_2671_1_85 p).2.2.2.2.2.2.2.2.2.2.1 (ec24571_2671_1_543 p))

private theorem ec24571_2671_1_841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_464 ec24571_2671_1_483) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_464 ec24571_2671_1_483 Bool.false Bool.false (ec24571_2671_1_837 p P)

private theorem ec24571_2671_1_842 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 15359)) ec24571_2671_1_439) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_439 Bool.false (nat_lit 15359) (ec24571_2671_1_840 p P)

private theorem ec24571_2671_1_843 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_368 ec24571_2671_1_395) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_368 ec24571_2671_1_395 Bool.false Bool.false (ec24571_2671_1_839 p P)

private theorem ec24571_2671_1_844 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec24571_2671_1_253 p P) ec24571_2671_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_286 ec24571_2671_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_680 p P (ec24571_2671_1_746 p P)

private theorem ec24571_2671_1_845 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_236 p) ec24571_2671_1_23)) (Nat.add ec24571_2671_1_264 ec24571_2671_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_738 p P (ec24571_2671_1_707 p P)

private theorem ec24571_2671_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2671_1_520 p P) (ec24571_2671_1_265 p) ec24571_2671_1_261 → @Eq Real (ec24571_2671_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_236 p) ec24571_2671_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_358 ec24571_2671_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_236 p) ec24571_2671_1_23) (ec24571_2671_1_265 p) ec24571_2671_1_358 ec24571_2671_1_261 (ec24571_2671_1_845 p P)

private theorem ec24571_2671_1_847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_49 ec24571_2671_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_282 ec24571_2671_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_693 p P (ec24571_2671_1_767 p P)

private theorem ec24571_2671_1_848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_282 ec24571_2671_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_847 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2671_1_849 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_436 Bool.false (nat_lit 255) (ec24571_2671_1_848 p P)

private theorem ec24571_2671_1_850 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_142 ec24571_2671_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_247 ec24571_2671_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_769 p P (ec24571_2671_1_719 p P)

private theorem ec24571_2671_1_851 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_247 ec24571_2671_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_850 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24571_2671_1_142 ec24571_2671_1_45 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec24571_2671_1_852 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 150865137)) ec24571_2671_1_349) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_349 Bool.false (nat_lit 150865137) (ec24571_2671_1_851 p P)

private theorem ec24571_2671_1_853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_47 ec24571_2671_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_389 ec24571_2671_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_787 p P (ec24571_2671_1_711 p P)

private theorem ec24571_2671_1_854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_389 ec24571_2671_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_853 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2671_1_855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 14335)) ec24571_2671_1_431) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_431 Bool.false (nat_lit 14335) (ec24571_2671_1_854 p P)

private theorem ec24571_2671_1_856 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_234 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_140 p) (ec24571_2671_1_202 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_293 ec24571_2671_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_667 p P (ec24571_2671_1_810 p P)

private theorem ec24571_2671_1_857 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2671_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2671_1_51 ec24571_2671_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_387 ec24571_2671_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_790 p P (ec24571_2671_1_714 p P)

private theorem ec24571_2671_1_858 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_387 ec24571_2671_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_857 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2671_1_859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 7565823)) ec24571_2671_1_429) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_429 Bool.false (nat_lit 7565823) (ec24571_2671_1_858 p P)

private theorem ec24571_2671_1_860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_430 ec24571_2671_1_435) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_430 ec24571_2671_1_435 Bool.false Bool.false (ec24571_2671_1_859 p P)

private theorem ec24571_2671_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_253 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_178 p) (ec24571_2671_1_202 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_376 ec24571_2671_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_818 p P (ec24571_2671_1_677 p P)

private theorem ec24571_2671_1_862 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_179 p) (ec24571_2671_1_79 p ec24571_2671_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_379 ec24571_2671_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_807 p P (ec24571_2671_1_751 p P)

private theorem ec24571_2671_1_863 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_379 ec24571_2671_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_862 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2671_1_175 p) (ec24571_2671_1_36 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec24571_2671_1_166 p) ((by decide +kernel))).1 (ec24571_2671_1_482 p))

private theorem ec24571_2671_1_864 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 14335)) ec24571_2671_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_423 Bool.false (nat_lit 14335) (ec24571_2671_1_863 p P)

private theorem ec24571_2671_1_865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_424 ec24571_2671_1_372) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_424 ec24571_2671_1_372 Bool.false Bool.false (ec24571_2671_1_864 p P)

private theorem ec24571_2671_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_382 ec24571_2671_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_804 p P (ec24571_2671_1_801 p P)

private theorem ec24571_2671_1_867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_375 ec24571_2671_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_820 p P (ec24571_2671_1_803 p P)

private theorem ec24571_2671_1_868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_373 ec24571_2671_1_445) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_829 p P (ec24571_2671_1_789 p P)

private theorem ec24571_2671_1_869 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2671_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_236 p) ec24571_2671_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_358 ec24571_2671_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_846 p P (ec24571_2671_1_736 p P)

private theorem ec24571_2671_1_870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_368 ec24571_2671_1_395) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_843 p P (ec24571_2671_1_784 p P)

private theorem ec24571_2671_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_468 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_455 ec24571_2671_1_468) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_455 ec24571_2671_1_468 Bool.false Bool.false (ec24571_2671_1_870 p P)

private theorem ec24571_2671_1_872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_358 ec24571_2671_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_869 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2671_1_262 p) (ec24571_2671_1_231 p) Bool.false (nat_lit 1) (nat_lit 100) (ec24571_2671_1_278 p) ((by decide +kernel))).1 (ec24571_2671_1_547 p))

private theorem ec24571_2671_1_873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ (nat_lit 255)) ec24571_2671_1_408) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P ec24571_2671_1_408 Bool.false (nat_lit 255) (ec24571_2671_1_872 p P)

private theorem ec24571_2671_1_874 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_398 ec24571_2671_1_437) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_785 p P (ec24571_2671_1_849 p P)

private theorem ec24571_2671_1_875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_266 ec24571_2671_1_351) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_777 p P (ec24571_2671_1_852 p P)

private theorem ec24571_2671_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_366 ec24571_2671_1_380) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_838 p P (ec24571_2671_1_814 p P)

private theorem ec24571_2671_1_877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_453 ec24571_2671_1_475) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_453 ec24571_2671_1_475 Bool.false Bool.false (ec24571_2671_1_876 p P)

private theorem ec24571_2671_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_452 ec24571_2671_1_457) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_708 p P (ec24571_2671_1_866 p P)

private theorem ec24571_2671_1_879 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_403 ec24571_2671_1_470) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_740 p P (ec24571_2671_1_868 p P)

private theorem ec24571_2671_1_880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_424 ec24571_2671_1_372) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_865 p P (ec24571_2671_1_828 p P)

private theorem ec24571_2671_1_881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_392 ec24571_2671_1_456) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_802 p P (ec24571_2671_1_867 p P)

private theorem ec24571_2671_1_882 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_463 ec24571_2671_1_494) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_463 ec24571_2671_1_494 Bool.false Bool.false (ec24571_2671_1_880 p P)

private theorem ec24571_2671_1_883 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_430 ec24571_2671_1_435) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_860 p P (ec24571_2671_1_855 p P)

private theorem ec24571_2671_1_884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_443 ec24571_2671_1_412) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_811 p P (ec24571_2671_1_873 p P)

private theorem ec24571_2671_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_464 ec24571_2671_1_483) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_841 p P (ec24571_2671_1_878 p P)

private theorem ec24571_2671_1_886 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_500 ec24571_2671_1_502) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_500 ec24571_2671_1_502 Bool.false Bool.false (ec24571_2671_1_885 p P)

private theorem ec24571_2671_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_394 ec24571_2671_1_473) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_762 p P (ec24571_2671_1_883 p P)

private theorem ec24571_2671_1_888 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_465 ec24571_2671_1_480) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_822 p P (ec24571_2671_1_879 p P)

private theorem ec24571_2671_1_889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_455 ec24571_2671_1_468) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_871 p P (ec24571_2671_1_874 p P)

private theorem ec24571_2671_1_890 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_499 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_490 ec24571_2671_1_499) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_490 ec24571_2671_1_499 Bool.false Bool.false (ec24571_2671_1_889 p P)

private theorem ec24571_2671_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_467 ec24571_2671_1_485) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_733 p P (ec24571_2671_1_887 p P)

private theorem ec24571_2671_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_453 ec24571_2671_1_475) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_877 p P (ec24571_2671_1_881 p P)

private theorem ec24571_2671_1_893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_490 ec24571_2671_1_499) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_890 p P (ec24571_2671_1_888 p P)

private theorem ec24571_2671_1_894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_500 ec24571_2671_1_502) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_886 p P (ec24571_2671_1_891 p P)

private theorem ec24571_2671_1_895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) ec24571_2671_1_542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add ec24571_2671_1_536 ec24571_2671_1_542) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P ec24571_2671_1_536 ec24571_2671_1_542 Bool.false Bool.false (ec24571_2671_1_893 p P)

private theorem ec24571_2671_1_896 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_526 p P

private theorem ec24571_2671_1_897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LT.lt Real Real.instLT (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_173 p) → @LE.le Real Real.instLE (ec24571_2671_1_173 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_240 p P

private theorem ec24571_2671_1_898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2671_1_520 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_532 p P

private theorem ec24571_2671_1_899 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_137 p) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2671_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_137 p) → @LE.le Real Real.instLE (ec24571_2671_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2671_1_194 P) → @LE.le Real Real.instLE (ec24571_2671_1_194 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_137 p) (ec24571_2671_1_194 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_194 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2671_1_228 p P

private theorem ec24571_2671_1_901 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p)) → @LT.lt Real Real.instLT (ec24571_2671_1_260 p) (ec24571_2671_1_900 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec24571_2671_1_900 p P) (ec24571_2671_1_260 p) h

private theorem ec24571_2671_1_902 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_900 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_262 p) (ec24571_2671_1_900 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404) ec24571_2671_1_29 (ec24571_2671_1_348 p) ec24571_2671_1_165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_262 p) (nat_lit 0) ec24571_2671_1_92 (ec24571_2671_1_356 p) (ec24571_2671_1_461 p) (nat_lit 99) ((by decide +kernel)) Bool.false (ec24571_2671_1_369 p Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24571_2671_1_353 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_232 p) (nat_lit 0) ec24571_2671_1_59 (ec24571_2671_1_355 p) (ec24571_2671_1_477 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_221 p) (ec24571_2671_1_232 p) ((ec24571_2671_1_220 p).2.2.1 ((ec24571_2671_1_208 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec24571_2671_1_27 (ec24571_2671_1_183 p) ec24571_2671_1_181 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_139 p) (nat_lit 0) ec24571_2671_1_72 (ec24571_2671_1_199 p) (ec24571_2671_1_357 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec24571_2671_1_243 p Bool.false Bool.false (ec24571_2671_1_216 p Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24571_2671_1_195 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2671_1_36 p) (nat_lit 0) ec24571_2671_1_87 (ec24571_2671_1_201 p) (ec24571_2671_1_299 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec24571_2671_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec24571_2671_1_149 p)).1)) (ec24571_2671_1_426 p))) (ec24571_2671_1_514 p))) (ec24571_2671_1_901 p P h)

private theorem ec24571_2671_1_903 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2671_1_173 p) (ec24571_2671_1_194 P)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p))) ↦ (ec24571_2671_1_897 p P).1 ((ec24571_2671_1_154 p).1 (ec24571_2671_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24571_2671_1_194 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24571_2671_1_194 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24571_2671_1_900 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec24571_2671_1_899 p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2671_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec24571_2671_1_902 p P h)))

private theorem ec24571_2671_1_904 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.Z p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) → Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.Z p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (h_1 : Not (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p))) ↦ ec24571_2671_1_555 p P (ec24571_2671_1_557 p P (ec24571_2671_1_898 p P ec24571_2671_1_508 ec24571_2671_1_541 Bool.true Bool.false (ec24571_2671_1_898 p P ec24571_2671_1_466 ec24571_2671_1_495 Bool.true Bool.false (ec24571_2671_1_898 p P ec24571_2671_1_419 ec24571_2671_1_406 Bool.true Bool.false (ec24571_2671_1_898 p P ec24571_2671_1_367 ec24571_2671_1_257 Bool.true Bool.true (ec24571_2671_1_896 p P ec24571_2671_1_365 Bool.true (nat_lit 255) (ec24571_2671_1_832 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec24571_2671_1_262 p) (ec24571_2671_1_900 p P) (ec24571_2671_1_901 p P h_1) (ec24571_2671_1_550 p)))) (ec24571_2671_1_781 p P)) (ec24571_2671_1_875 p P)) (ec24571_2671_1_892 p P)) (ec24571_2671_1_894 p P)) (ec24571_2671_1_895 p P (ec24571_2671_1_898 p P ec24571_2671_1_506 ec24571_2671_1_505 Bool.false Bool.false (ec24571_2671_1_882 p P (ec24571_2671_1_700 p P (ec24571_2671_1_898 p P ec24571_2671_1_434 ec24571_2671_1_440 Bool.false Bool.false (ec24571_2671_1_896 p P ec24571_2671_1_432 Bool.false (nat_lit 255) (ec24571_2671_1_856 p P ((ec24571_2671_1_899 p P).2.2.2.2.2.1 (ec24571_2671_1_902 p P h_1)))) (ec24571_2671_1_842 p P)))) (ec24571_2671_1_898 p P ec24571_2671_1_469 ec24571_2671_1_488 Bool.false Bool.false (ec24571_2671_1_741 p P (ec24571_2671_1_896 p P ec24571_2671_1_359 Bool.false (nat_lit 255) (ec24571_2671_1_844 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24571_2671_1_249 p P) ec24571_2671_1_45 h (ec24571_2671_1_903 p P h_1))))) (ec24571_2671_1_898 p P ec24571_2671_1_428 ec24571_2671_1_472 Bool.false Bool.false (ec24571_2671_1_896 p P ec24571_2671_1_427 Bool.false (nat_lit 255) (ec24571_2671_1_861 p P ((ec24571_2671_1_897 p P).2.2.2.2.2.2.2.2.2.2.1 (ec24571_2671_1_903 p P h_1)))) (ec24571_2671_1_884 p P)))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma tiny_letter_q846_oai {P : Plane} (h : p.Z * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ δ p := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec24571_2671_1_230 p P) (ec24571_2671_1_260 p)) (ec24571_2671_1_904 p P h))

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_letter_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_letter_q846_oai
