-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3624_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:55:42.323226+00:00
-- url     : https://prove2.me/submissions/7c210692-e256-4777-a0a3-cd68dbf4acc5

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

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) :=
  ⟨weak_mul, fun h => by rw [RealTerm.add, add_comm, mul_comm]; exact weak_mul h⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec64359_4088_1_26 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_4088_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_4088_1_45 q p)

private theorem ec64359_4088_1_67 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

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

private theorem ec64359_4088_1_162 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_177 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec64359_4088_1_127

private theorem ec64359_4088_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec64359_4088_1_127

private theorem ec64359_4088_1_196 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_127) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec64359_4088_1_127 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec64359_4088_1_127

private theorem ec64359_4088_1_199 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec64359_4088_1_127

private theorem ec64359_4088_1_208 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec64359_4088_1_127), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 s ec64359_4088_1_127 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec64359_4088_1_127

private theorem ec64359_4088_1_276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_282 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec64359_4088_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_58 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_78 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_323 q p).2.1

private theorem ec64359_4088_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_398 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_398 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_398 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_398 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_398 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_398 q p)

private theorem ec64359_4088_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_395 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_395 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_395 q p)

private theorem ec64359_4088_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_4088_1_443 q p)

private theorem ec64359_4088_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_4088_1_384 ec64359_4088_1_87) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_4088_1_87) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_4088_1_87) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_4088_1_384 ec64359_4088_1_87 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_4088_1_523 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec64359_4088_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec64359_4088_1_109)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_403 ec64359_4088_1_109 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec64359_4088_1_571 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513

private theorem ec64359_4088_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 ec64359_4088_1_110 ec64359_4088_1_513 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513

private theorem ec64359_4088_1_574 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513

private theorem ec64359_4088_1_575 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513

private theorem ec64359_4088_1_579 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_573

private theorem ec64359_4088_1_585 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_573 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_573 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_573

private theorem ec64359_4088_1_587 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_573 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec64359_4088_1_573

private theorem ec64359_4088_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_4088_1_391 (ec64359_4088_1_395 q p)) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_4088_1_391 (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec64359_4088_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LE.le Real Real.instLE (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_438 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_438 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_460 q p (ec64359_4088_1_438 q p)

private theorem ec64359_4088_1_756 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 ec64359_4088_1_207 ec64359_4088_1_614 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614

private theorem ec64359_4088_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614

private theorem ec64359_4088_1_762 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_207 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614

private theorem ec64359_4088_1_777 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_207 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614

private theorem ec64359_4088_1_781 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_778

private theorem ec64359_4088_1_782 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_778 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_778 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_778

private theorem ec64359_4088_1_783 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_778 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_778 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec64359_4088_1_778

private theorem ec64359_4088_1_784 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_778 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_778 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_778 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_778

private theorem ec64359_4088_1_785 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_778 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec64359_4088_1_778

private theorem ec64359_4088_1_794 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663

private theorem ec64359_4088_1_805 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 ec64359_4088_1_111 ec64359_4088_1_663 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663

private theorem ec64359_4088_1_806 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663

private theorem ec64359_4088_1_807 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663

private theorem ec64359_4088_1_816 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_808 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_808 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec64359_4088_1_808

private theorem ec64359_4088_1_817 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_808

private theorem ec64359_4088_1_818 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_808 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec64359_4088_1_808

private theorem ec64359_4088_1_822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_138 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)

private theorem ec64359_4088_1_825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_138 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)

private theorem ec64359_4088_1_828 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_833 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_836 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219488) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219488) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219488) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)

private theorem ec64359_4088_1_843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_66 ec64359_4088_1_729 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) ec64359_4088_1_138 (ec64359_4088_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p)

private theorem ec64359_4088_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_834 q p)

private theorem ec64359_4088_1_855 :
    @LE.le Real Real.instLE ec64359_4088_1_109 ec64359_4088_1_403 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec64359_4088_1_403 ec64359_4088_1_109 ec64359_4088_1_523

private theorem ec64359_4088_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_834 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_834 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_834 q p)

private theorem ec64359_4088_1_857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_834 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_834 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_834 q p)

private theorem ec64359_4088_1_930 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_75 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)

private theorem ec64359_4088_1_936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p) ec64359_4088_1_75 (ec64359_4088_1_876 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)

private theorem ec64359_4088_1_947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_75 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)

private theorem ec64359_4088_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_944 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_944 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_944 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_944 q p)

private theorem ec64359_4088_1_950 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_4088_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_4088_1_549 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_4088_1_492

private theorem ec64359_4088_1_994 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 d t :=
  ec64359_4088_1_199 ec64359_4088_1_898

private theorem ec64359_4088_1_995 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_127 d) :=
  ec64359_4088_1_193 ec64359_4088_1_898

private theorem ec64359_4088_1_997 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 ec64359_4088_1_127 ec64359_4088_1_898 :=
  ec64359_4088_1_208 ec64359_4088_1_898

private theorem ec64359_4088_1_998 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_127 d) :=
  ec64359_4088_1_177 ec64359_4088_1_898

private theorem ec64359_4088_1_1000 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_996 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_996 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_996

private theorem ec64359_4088_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) ec64359_4088_1_127 (ec64359_4088_1_910 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_208 (ec64359_4088_1_910 q p)

private theorem ec64359_4088_1_1003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_199 (ec64359_4088_1_910 q p)

private theorem ec64359_4088_1_1013 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_996 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec64359_4088_1_996 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec64359_4088_1_996

private theorem ec64359_4088_1_1015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_127 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_177 (ec64359_4088_1_910 q p)

private theorem ec64359_4088_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_127 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_193 (ec64359_4088_1_910 q p)

private theorem ec64359_4088_1_1028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1001 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1001 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1001 q p)

private theorem ec64359_4088_1_1029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1001 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1001 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1001 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1001 q p)

private theorem ec64359_4088_1_1030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1001 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1001 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1001 q p)

private theorem ec64359_4088_1_1102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1032 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1032 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_65 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_114 (ec64359_4088_1_1032 q p)

private theorem ec64359_4088_1_1111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1032 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1032 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_65 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_113 (ec64359_4088_1_1032 q p)

private theorem ec64359_4088_1_1112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1032 q p) ec64359_4088_1_65 (ec64359_4088_1_1032 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_136 (ec64359_4088_1_1032 q p)

private theorem ec64359_4088_1_1228 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 ec64359_4088_1_89 ec64359_4088_1_393 :=
  ec64359_4088_1_571 ec64359_4088_1_89 ec64359_4088_1_57 ec64359_4088_1_393 ec64359_4088_1_572

private theorem ec64359_4088_1_1235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec64359_4088_1_628 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec64359_4088_1_395 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec64359_4088_1_628 q p) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 0) (ec64359_4088_1_616 q p)

private theorem ec64359_4088_1_1237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)

private theorem ec64359_4088_1_1239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)

private theorem ec64359_4088_1_1240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_189 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)

private theorem ec64359_4088_1_1243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_189 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)

private theorem ec64359_4088_1_1246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1244 q p)

private theorem ec64359_4088_1_1247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1244 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1244 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1244 q p)

private theorem ec64359_4088_1_1248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1244 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1244 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1244 q p)

private theorem ec64359_4088_1_1249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1244 q p)

private theorem ec64359_4088_1_1250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1244 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1244 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1244 q p)

private theorem ec64359_4088_1_1254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_197 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)

private theorem ec64359_4088_1_1255 :
    @LE.le Real Real.instLE ec64359_4088_1_109 ec64359_4088_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec64359_4088_1_109 ec64359_4088_1_403 ec64359_4088_1_55 ec64359_4088_1_855 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec64359_4088_1_55 ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

private theorem ec64359_4088_1_1256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_197 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)

private theorem ec64359_4088_1_1258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)

private theorem ec64359_4088_1_1259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)

private theorem ec64359_4088_1_1262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1257 q p)

private theorem ec64359_4088_1_1268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1257 q p)

private theorem ec64359_4088_1_1271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1257 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1257 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1257 q p)

private theorem ec64359_4088_1_1273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1257 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1257 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1257 q p)

private theorem ec64359_4088_1_1408 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 ec64359_4088_1_115 ec64359_4088_1_516 :=
  ec64359_4088_1_761 ec64359_4088_1_115 ec64359_4088_1_55 ec64359_4088_1_516 ec64359_4088_1_756

private theorem ec64359_4088_1_1465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 ec64359_4088_1_71 ec64359_4088_1_556 :=
  ec64359_4088_1_794 ec64359_4088_1_71 ec64359_4088_1_57 ec64359_4088_1_556 ec64359_4088_1_805

private theorem ec64359_4088_1_1504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) ec64359_4088_1_60 (ec64359_4088_1_401 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_836 q p ec64359_4088_1_60 (ec64359_4088_1_419 q p) (ec64359_4088_1_401 q p) (ec64359_4088_1_849 q p)

private theorem ec64359_4088_1_1505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 ec64359_4088_1_4 ec64359_4088_1_258 :=
  ec64359_4088_1_571 ec64359_4088_1_4 ec64359_4088_1_50 ec64359_4088_1_258 ec64359_4088_1_1228

private theorem ec64359_4088_1_1512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_261 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843

private theorem ec64359_4088_1_1589 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p) ec64359_4088_1_48 ec64359_4088_1_238 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p) ec64359_4088_1_48 (ec64359_4088_1_628 q p) ec64359_4088_1_238 (ec64359_4088_1_936 q p)

private theorem ec64359_4088_1_1601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 ec64359_4088_1_64 ec64359_4088_1_754 :=
  ec64359_4088_1_994 ec64359_4088_1_64 ec64359_4088_1_56 ec64359_4088_1_754 ec64359_4088_1_997

private theorem ec64359_4088_1_1609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) ec64359_4088_1_64 ec64359_4088_1_755 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1003 q p ec64359_4088_1_64 (ec64359_4088_1_72 q p) ec64359_4088_1_755 (ec64359_4088_1_1002 q p)

private theorem ec64359_4088_1_1615 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 ec64359_4088_1_80 ec64359_4088_1_396 :=
  ec64359_4088_1_761 ec64359_4088_1_80 ec64359_4088_1_50 ec64359_4088_1_396 ec64359_4088_1_1408

private theorem ec64359_4088_1_1619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 (ec64359_4088_1_1032 q p) ec64359_4088_1_20 (ec64359_4088_1_457 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_130 (ec64359_4088_1_1032 q p) ec64359_4088_1_20 (ec64359_4088_1_628 q p) (ec64359_4088_1_457 q p) (ec64359_4088_1_1112 q p)

private theorem ec64359_4088_1_1631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) ec64359_4088_1_33 ec64359_4088_1_259 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_836 q p ec64359_4088_1_33 (ec64359_4088_1_72 q p) ec64359_4088_1_259 (ec64359_4088_1_1504 q p)

private theorem ec64359_4088_1_1636 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 ec64359_4088_1_37 ec64359_4088_1_246 :=
  ec64359_4088_1_794 ec64359_4088_1_37 ec64359_4088_1_403 ec64359_4088_1_246 ec64359_4088_1_1465

private theorem ec64359_4088_1_1640 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_75 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_947 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec64359_4088_1_1589 q p)

private theorem ec64359_4088_1_1661 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 ec64359_4088_1_12 ec64359_4088_1_241 :=
  ec64359_4088_1_761 ec64359_4088_1_12 ec64359_4088_1_56 ec64359_4088_1_241 ec64359_4088_1_1615

private theorem ec64359_4088_1_1688 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 ec64359_4088_1_898 ec64359_4088_1_23 ec64359_4088_1_611 :=
  ec64359_4088_1_994 ec64359_4088_1_23 ec64359_4088_1_109 ec64359_4088_1_611 ec64359_4088_1_1601

private theorem ec64359_4088_1_1689 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) ec64359_4088_1_143 (ec64359_4088_1_1181 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1239 q p ec64359_4088_1_143 ec64359_4088_1_55 (ec64359_4088_1_1181 q p) (ec64359_4088_1_1237 q p)

private theorem ec64359_4088_1_1690 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec64359_4088_1_127 (ec64359_4088_1_910 q p) ec64359_4088_1_23 ec64359_4088_1_247 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1003 q p ec64359_4088_1_23 ec64359_4088_1_560 ec64359_4088_1_247 (ec64359_4088_1_1609 q p)

private theorem ec64359_4088_1_1698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) ec64359_4088_1_117 ec64359_4088_1_725 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1258 q p ec64359_4088_1_117 (ec64359_4088_1_664 q p) ec64359_4088_1_725 (ec64359_4088_1_1259 q p)

private theorem ec64359_4088_1_1712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_207 (nat_lit 1)) :=
  ec64359_4088_1_777 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec64359_4088_1_1661

private theorem ec64359_4088_1_1768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) ec64359_4088_1_61 ec64359_4088_1_445 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1258 q p ec64359_4088_1_61 ec64359_4088_1_403 ec64359_4088_1_445 (ec64359_4088_1_1698 q p)

private theorem ec64359_4088_1_1773 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) ec64359_4088_1_82 (ec64359_4088_1_562 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1239 q p ec64359_4088_1_82 (ec64359_4088_1_664 q p) (ec64359_4088_1_562 q p) (ec64359_4088_1_1689 q p)

private theorem ec64359_4088_1_1812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) ec64359_4088_1_36 ec64359_4088_1_240 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1258 q p ec64359_4088_1_36 ec64359_4088_1_169 ec64359_4088_1_240 (ec64359_4088_1_1768 q p)

private theorem ec64359_4088_1_1835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) ec64359_4088_1_2 ec64359_4088_1_233 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1239 q p ec64359_4088_1_2 (ec64359_4088_1_419 q p) ec64359_4088_1_233 (ec64359_4088_1_1773 q p)

private theorem ec64359_4088_1_1848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_197 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1256 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26572)) (ec64359_4088_1_1812 q p)

private theorem ec64359_4088_1_1856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_189 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1240 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25564)) (ec64359_4088_1_1835 q p)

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

private theorem ec64359_4088_1_1991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_2001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_628 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_4088_1_628 q p) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec64359_4088_1_616 q p) (@Eq.refl Bool Bool.true)).1 (ec64359_4088_1_1974 q p)

private theorem ec64359_4088_1_2126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_666 q p).1 (ec64359_4088_1_1977 q p) ((ec64359_4088_1_421 q p).2.1 (ec64359_4088_1_1974 q p))

private theorem ec64359_4088_1_2127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_438 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_666 q p).2.2.2.2.2.2.2.2.2.2.1 (ec64359_4088_1_2126 q p)

private theorem ec64359_4088_1_2133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_599 (ec64359_4088_1_1976 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_599 ec64359_4088_1_57 (ec64359_4088_1_1976 q p P) (ec64359_4088_1_1997 q p P)

private theorem ec64359_4088_1_2144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_578 (ec64359_4088_1_1964 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_578 (ec64359_4088_1_416 q p) (ec64359_4088_1_1964 q p P) (ec64359_4088_1_2133 q p P)

private theorem ec64359_4088_1_2151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec64359_4088_1_996 (Nat.add ec64359_4088_1_494 ec64359_4088_1_465) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_996 ec64359_4088_1_494 ec64359_4088_1_465 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec64359_4088_1_996 ec64359_4088_1_154 ec64359_4088_1_107 ec64359_4088_1_308 ec64359_4088_1_346 (ec64359_4088_1_1000 ec64359_4088_1_109 ec64359_4088_1_253 (nat_lit 425) (ec64359_4088_1_998 ec64359_4088_1_23 ec64359_4088_1_109 ec64359_4088_1_611 ec64359_4088_1_1601)) (ec64359_4088_1_1013 ec64359_4088_1_56 ec64359_4088_1_321 (nat_lit 32) (ec64359_4088_1_995 ec64359_4088_1_64 ec64359_4088_1_56 ec64359_4088_1_754 ec64359_4088_1_997)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec64359_4088_1_207 ec64359_4088_1_614 (Nat.add ec64359_4088_1_519 ec64359_4088_1_1120) ec64359_4088_1_154 ec64359_4088_1_107 (Nat.mul (nat_lit 425) ec64359_4088_1_251) (Nat.mul (nat_lit 32) ec64359_4088_1_286) (ec64359_4088_1_785 ec64359_4088_1_109 ec64359_4088_1_251 (nat_lit 425) (ec64359_4088_1_762 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec64359_4088_1_1661)) (ec64359_4088_1_781 ec64359_4088_1_56 ec64359_4088_1_286 (nat_lit 32) (ec64359_4088_1_777 ec64359_4088_1_12 ec64359_4088_1_56 ec64359_4088_1_241 ec64359_4088_1_1615)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec64359_4088_1_784 ec64359_4088_1_519 ec64359_4088_1_1120 Bool.false Bool.false (ec64359_4088_1_782 ec64359_4088_1_493 Bool.false (nat_lit 127) (ec64359_4088_1_783 ec64359_4088_1_109 ec64359_4088_1_55 ec64359_4088_1_255 ec64359_4088_1_366 ec64359_4088_1_1712 (ec64359_4088_1_762 ec64359_4088_1_115 ec64359_4088_1_55 ec64359_4088_1_516 ec64359_4088_1_756) ec64359_4088_1_1255)) (ec64359_4088_1_784 ec64359_4088_1_507 ec64359_4088_1_733 Bool.false Bool.false (ec64359_4088_1_783 ec64359_4088_1_152 ec64359_4088_1_100 ec64359_4088_1_284 ec64359_4088_1_370 (ec64359_4088_1_781 ec64359_4088_1_109 ec64359_4088_1_255 (nat_lit 297) ec64359_4088_1_1712) (ec64359_4088_1_785 ec64359_4088_1_50 ec64359_4088_1_330 (nat_lit 32) (ec64359_4088_1_762 ec64359_4088_1_80 ec64359_4088_1_50 ec64359_4088_1_396 ec64359_4088_1_1408)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec64359_4088_1_110 ec64359_4088_1_513 (Nat.add ec64359_4088_1_503 ec64359_4088_1_500) ec64359_4088_1_152 ec64359_4088_1_100 (Nat.mul (nat_lit 297) ec64359_4088_1_184) (Nat.mul (nat_lit 32) ec64359_4088_1_236) (ec64359_4088_1_587 ec64359_4088_1_109 ec64359_4088_1_184 (nat_lit 297) (ec64359_4088_1_575 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec64359_4088_1_1505)) (ec64359_4088_1_579 ec64359_4088_1_50 ec64359_4088_1_236 (nat_lit 32) (ec64359_4088_1_574 ec64359_4088_1_4 ec64359_4088_1_50 ec64359_4088_1_258 ec64359_4088_1_1228)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_573 ec64359_4088_1_503 ec64359_4088_1_500 Bool.false Bool.false (ec64359_4088_1_585 ec64359_4088_1_473 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec64359_4088_1_573 ec64359_4088_1_152 ec64359_4088_1_93 ec64359_4088_1_249 ec64359_4088_1_331 (ec64359_4088_1_579 ec64359_4088_1_109 ec64359_4088_1_174 (nat_lit 297) (ec64359_4088_1_574 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec64359_4088_1_1505)) (ec64359_4088_1_587 ec64359_4088_1_57 ec64359_4088_1_310 (nat_lit 128) (ec64359_4088_1_575 ec64359_4088_1_89 ec64359_4088_1_57 ec64359_4088_1_393 ec64359_4088_1_572)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec64359_4088_1_111 ec64359_4088_1_663 (Nat.add ec64359_4088_1_446 ec64359_4088_1_487) ec64359_4088_1_152 ec64359_4088_1_93 (Nat.mul (nat_lit 297) ec64359_4088_1_170) (Nat.mul (nat_lit 128) ec64359_4088_1_319) (ec64359_4088_1_818 ec64359_4088_1_109 ec64359_4088_1_170 (nat_lit 297) (ec64359_4088_1_806 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec64359_4088_1_1636)) (ec64359_4088_1_817 ec64359_4088_1_57 ec64359_4088_1_319 (nat_lit 128) (ec64359_4088_1_807 ec64359_4088_1_71 ec64359_4088_1_57 ec64359_4088_1_556 ec64359_4088_1_805)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_808 ec64359_4088_1_446 ec64359_4088_1_487 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_808 ec64359_4088_1_402 Bool.false (nat_lit 593) (ec64359_4088_1_816 ec64359_4088_1_109 ec64359_4088_1_403 ec64359_4088_1_211 ec64359_4088_1_273 (ec64359_4088_1_807 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec64359_4088_1_1636) (ec64359_4088_1_806 ec64359_4088_1_37 ec64359_4088_1_403 ec64359_4088_1_246 ec64359_4088_1_1465) ec64359_4088_1_855)) (ec64359_4088_1_816 ec64359_4088_1_436 ec64359_4088_1_90 ec64359_4088_1_318 ec64359_4088_1_338 (ec64359_4088_1_817 ec64359_4088_1_403 ec64359_4088_1_235 (nat_lit 594) (ec64359_4088_1_807 ec64359_4088_1_37 ec64359_4088_1_403 ec64359_4088_1_246 ec64359_4088_1_1465)) (ec64359_4088_1_818 ec64359_4088_1_57 ec64359_4088_1_320 (nat_lit 256) (ec64359_4088_1_806 ec64359_4088_1_71 ec64359_4088_1_57 ec64359_4088_1_556 ec64359_4088_1_805)) ec64359_4088_1_282))))) (ec64359_4088_1_585 ec64359_4088_1_474 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_573 ec64359_4088_1_96 ec64359_4088_1_50 ec64359_4088_1_339 ec64359_4088_1_229 (ec64359_4088_1_579 ec64359_4088_1_57 ec64359_4088_1_311 (nat_lit 4) (ec64359_4088_1_574 ec64359_4088_1_89 ec64359_4088_1_57 ec64359_4088_1_393 ec64359_4088_1_572)) (ec64359_4088_1_575 ec64359_4088_1_4 ec64359_4088_1_50 ec64359_4088_1_258 ec64359_4088_1_1228) ec64359_4088_1_162))))) (ec64359_4088_1_782 ec64359_4088_1_675 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_778 ec64359_4088_1_265 ec64359_4088_1_56 ec64359_4088_1_546 ec64359_4088_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec64359_4088_1_778 ec64359_4088_1_102 ec64359_4088_1_50 ec64359_4088_1_380 ec64359_4088_1_335 (ec64359_4088_1_781 ec64359_4088_1_55 ec64359_4088_1_358 (nat_lit 4) (ec64359_4088_1_777 ec64359_4088_1_115 ec64359_4088_1_55 ec64359_4088_1_516 ec64359_4088_1_756)) (ec64359_4088_1_777 ec64359_4088_1_80 ec64359_4088_1_50 ec64359_4088_1_396 ec64359_4088_1_1408)) (ec64359_4088_1_762 ec64359_4088_1_12 ec64359_4088_1_56 ec64359_4088_1_241 ec64359_4088_1_1615) ec64359_4088_1_276)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_996 ec64359_4088_1_430 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_996 ec64359_4088_1_56 ec64359_4088_1_560 ec64359_4088_1_288 ec64359_4088_1_212 (ec64359_4088_1_998 ec64359_4088_1_64 ec64359_4088_1_56 ec64359_4088_1_754 ec64359_4088_1_997) (ec64359_4088_1_995 (nat_lit 1) ec64359_4088_1_560 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec64359_4088_1_1688) ec64359_4088_1_950))

private theorem ec64359_4088_1_2171 :
    @LE.le Real Real.instLE ec64359_4088_1_154 ec64359_4088_1_576 :=
  ec64359_4088_1_196 ec64359_4088_1_898 (Nat.add ec64359_4088_1_494 ec64359_4088_1_465) ec64359_4088_1_154 ec64359_4088_1_576 (Nat.mul (nat_lit 425) ec64359_4088_1_264) (Nat.mul (nat_lit 32) ec64359_4088_1_178) (ec64359_4088_1_1013 ec64359_4088_1_109 ec64359_4088_1_264 (nat_lit 425) (ec64359_4088_1_995 ec64359_4088_1_23 ec64359_4088_1_109 ec64359_4088_1_611 ec64359_4088_1_1601)) (ec64359_4088_1_1000 ec64359_4088_1_560 ec64359_4088_1_178 (nat_lit 32) (ec64359_4088_1_998 (nat_lit 1) ec64359_4088_1_560 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec64359_4088_1_1688)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec64359_4088_1_2151

private theorem ec64359_4088_1_2180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_568 (ec64359_4088_1_1951 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_568 ec64359_4088_1_50 (ec64359_4088_1_1951 q p P) (ec64359_4088_1_2144 q p P)

private theorem ec64359_4088_1_2184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1001 q p) (Nat.add ec64359_4088_1_242 ec64359_4088_1_299) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1029 q p ec64359_4088_1_154 ec64359_4088_1_576 ec64359_4088_1_242 ec64359_4088_1_299 (ec64359_4088_1_1028 q p ec64359_4088_1_109 ec64359_4088_1_178 (nat_lit 425) (ec64359_4088_1_1015 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec64359_4088_1_1690 q p))) (ec64359_4088_1_1030 q p ec64359_4088_1_560 ec64359_4088_1_264 (nat_lit 32) (ec64359_4088_1_1019 q p ec64359_4088_1_23 ec64359_4088_1_560 ec64359_4088_1_247 (ec64359_4088_1_1609 q p))) ec64359_4088_1_2171

private theorem ec64359_4088_1_2202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1001 q p) ec64359_4088_1_481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1001 q p) (Nat.add ec64359_4088_1_449 ec64359_4088_1_481) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1001 q p) ec64359_4088_1_449 ec64359_4088_1_481 Bool.false Bool.false (ec64359_4088_1_2184 q p)

private theorem ec64359_4088_1_2222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_553 (ec64359_4088_1_1943 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_553 ec64359_4088_1_56 (ec64359_4088_1_1943 q p P) (ec64359_4088_1_2180 q p P)

private theorem ec64359_4088_1_2227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1001 q p) (Nat.add ec64359_4088_1_449 ec64359_4088_1_481) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_2202 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1001 q p) ec64359_4088_1_452 Bool.false (nat_lit 31) (ec64359_4088_1_1029 q p ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_253 ec64359_4088_1_321 (ec64359_4088_1_1015 q p ec64359_4088_1_23 ec64359_4088_1_560 ec64359_4088_1_247 (ec64359_4088_1_1609 q p)) (ec64359_4088_1_1019 q p ec64359_4088_1_64 (ec64359_4088_1_72 q p) ec64359_4088_1_755 (ec64359_4088_1_1002 q p)) (ec64359_4088_1_1971 q p)))

private theorem ec64359_4088_1_2233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec64359_4088_1_154 (ec64359_4088_1_137 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_196 (ec64359_4088_1_910 q p) (Nat.add ec64359_4088_1_449 ec64359_4088_1_481) ec64359_4088_1_154 (ec64359_4088_1_137 q p) (Nat.mul (nat_lit 425) ec64359_4088_1_212) (Nat.mul (nat_lit 32) ec64359_4088_1_288) (ec64359_4088_1_1030 q p ec64359_4088_1_109 ec64359_4088_1_212 (nat_lit 425) (ec64359_4088_1_1019 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec64359_4088_1_1690 q p))) (ec64359_4088_1_1028 q p (ec64359_4088_1_72 q p) ec64359_4088_1_288 (nat_lit 32) (ec64359_4088_1_1015 q p ec64359_4088_1_64 (ec64359_4088_1_72 q p) ec64359_4088_1_755 (ec64359_4088_1_1002 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec64359_4088_1_2227 q p)

private theorem ec64359_4088_1_2254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) (Nat.add ec64359_4088_1_268 ec64359_4088_1_315) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_834 q p) ec64359_4088_1_154 (ec64359_4088_1_137 q p) ec64359_4088_1_268 ec64359_4088_1_315 (ec64359_4088_1_856 q p ec64359_4088_1_109 ec64359_4088_1_172 (nat_lit 425) (ec64359_4088_1_825 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488)) (ec64359_4088_1_1631 q p))) (ec64359_4088_1_857 q p (ec64359_4088_1_72 q p) ec64359_4088_1_239 (nat_lit 32) (ec64359_4088_1_822 q p ec64359_4088_1_33 (ec64359_4088_1_72 q p) ec64359_4088_1_259 (ec64359_4088_1_1504 q p))) (ec64359_4088_1_2233 q p)

private theorem ec64359_4088_1_2255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) (Nat.mul (Nat.succ (nat_lit 119)) ec64359_4088_1_462) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_854 q p ec64359_4088_1_462 Bool.false (nat_lit 119) (ec64359_4088_1_2254 q p)

private theorem ec64359_4088_1_2256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) ec64359_4088_1_505 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) (Nat.add ec64359_4088_1_482 ec64359_4088_1_505) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_834 q p) ec64359_4088_1_482 ec64359_4088_1_505 Bool.false Bool.false (ec64359_4088_1_2255 q p)

private theorem ec64359_4088_1_2261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_834 q p) (Nat.add ec64359_4088_1_482 ec64359_4088_1_505) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_2256 q p (ec64359_4088_1_854 q p ec64359_4088_1_468 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_834 q p) (ec64359_4088_1_121 q p) (ec64359_4088_1_419 q p) ec64359_4088_1_312 ec64359_4088_1_291 (ec64359_4088_1_856 q p (ec64359_4088_1_72 q p) ec64359_4088_1_224 (nat_lit 120) (ec64359_4088_1_825 q p ec64359_4088_1_33 (ec64359_4088_1_72 q p) ec64359_4088_1_259 (ec64359_4088_1_1504 q p))) (ec64359_4088_1_822 q p ec64359_4088_1_60 (ec64359_4088_1_419 q p) (ec64359_4088_1_401 q p) (ec64359_4088_1_849 q p)) (ec64359_4088_1_327 q p)))

private theorem ec64359_4088_1_2263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_538 (ec64359_4088_1_1940 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_538 (ec64359_4088_1_450 q p) (ec64359_4088_1_1940 q p P) (ec64359_4088_1_2222 q p P)

private theorem ec64359_4088_1_2275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec64359_4088_1_161 (ec64359_4088_1_444 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 219488) ec64359_4088_1_138 (ec64359_4088_1_701 q p) (Nat.add ec64359_4088_1_482 ec64359_4088_1_505) ec64359_4088_1_161 (ec64359_4088_1_444 q p) (Nat.mul (nat_lit 6375) ec64359_4088_1_213) (Nat.mul (nat_lit 4) ec64359_4088_1_287) (ec64359_4088_1_857 q p ec64359_4088_1_109 ec64359_4088_1_213 (nat_lit 6375) (ec64359_4088_1_822 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488)) (ec64359_4088_1_1631 q p))) (ec64359_4088_1_856 q p (ec64359_4088_1_419 q p) ec64359_4088_1_287 (nat_lit 4) (ec64359_4088_1_825 q p ec64359_4088_1_60 (ec64359_4088_1_419 q p) (ec64359_4088_1_401 q p) (ec64359_4088_1_849 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec64359_4088_1_2261 q p)

private theorem ec64359_4088_1_2310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) (Nat.add ec64359_4088_1_309 ec64359_4088_1_352) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1248 q p ec64359_4088_1_161 (ec64359_4088_1_444 q p) ec64359_4088_1_309 ec64359_4088_1_352 (ec64359_4088_1_1247 q p ec64359_4088_1_109 ec64359_4088_1_225 (nat_lit 6375) (ec64359_4088_1_1856 q p)) (ec64359_4088_1_1250 q p (ec64359_4088_1_419 q p) ec64359_4088_1_307 (nat_lit 4) (ec64359_4088_1_1243 q p ec64359_4088_1_2 (ec64359_4088_1_419 q p) ec64359_4088_1_233 (ec64359_4088_1_1773 q p))) (ec64359_4088_1_2275 q p)

private theorem ec64359_4088_1_2312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) ec64359_4088_1_1117 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) (Nat.add ec64359_4088_1_485 ec64359_4088_1_1117) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1246 q p ec64359_4088_1_485 ec64359_4088_1_1117 Bool.false Bool.false (ec64359_4088_1_2310 q p)

private theorem ec64359_4088_1_2320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_536 (ec64359_4088_1_1939 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_536 (ec64359_4088_1_613 P) (ec64359_4088_1_1939 q p P) (ec64359_4088_1_2263 q p P)

private theorem ec64359_4088_1_2321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_613 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_536) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_536 (ec64359_4088_1_613 P) (ec64359_4088_1_1939 q p P) (ec64359_4088_1_2263 q p P)

private theorem ec64359_4088_1_2380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_508 (ec64359_4088_1_1936 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_508 (ec64359_4088_1_419 q p) (ec64359_4088_1_1936 q p P) (ec64359_4088_1_2320 q p P)

private theorem ec64359_4088_1_2416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1244 q p) (Nat.add ec64359_4088_1_485 ec64359_4088_1_1117) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_2312 q p (ec64359_4088_1_1246 q p ec64359_4088_1_520 ec64359_4088_1_702 Bool.false Bool.false (ec64359_4088_1_1249 q p ec64359_4088_1_495 Bool.false (nat_lit 3) (ec64359_4088_1_1248 q p ec64359_4088_1_109 ec64359_4088_1_55 ec64359_4088_1_225 ec64359_4088_1_356 (ec64359_4088_1_1856 q p) (ec64359_4088_1_1243 q p ec64359_4088_1_143 ec64359_4088_1_55 (ec64359_4088_1_1181 q p) (ec64359_4088_1_1237 q p)) ec64359_4088_1_1255)) (ec64359_4088_1_1249 q p ec64359_4088_1_649 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_1244 q p) (ec64359_4088_1_477 q p) (ec64359_4088_1_664 q p) ec64359_4088_1_515 ec64359_4088_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_4088_1_1244 q p) (ec64359_4088_1_419 q p) ec64359_4088_1_55 ec64359_4088_1_305 ec64359_4088_1_372 (ec64359_4088_1_1240 q p ec64359_4088_1_2 (ec64359_4088_1_419 q p) ec64359_4088_1_233 (ec64359_4088_1_1773 q p)) (ec64359_4088_1_1240 q p ec64359_4088_1_143 ec64359_4088_1_55 (ec64359_4088_1_1181 q p) (ec64359_4088_1_1237 q p))) (ec64359_4088_1_1243 q p ec64359_4088_1_82 (ec64359_4088_1_664 q p) (ec64359_4088_1_562 q p) (ec64359_4088_1_1689 q p)) (ec64359_4088_1_2019 q p))))

private theorem ec64359_4088_1_2421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_491 (ec64359_4088_1_1901 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_491 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1901 q p P) (ec64359_4088_1_2380 q p P)

private theorem ec64359_4088_1_2427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec64359_4088_1_153 (ec64359_4088_1_700 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 25564) ec64359_4088_1_189 (ec64359_4088_1_1209 q p) (Nat.add ec64359_4088_1_485 ec64359_4088_1_1117) ec64359_4088_1_153 (ec64359_4088_1_700 q p) (Nat.mul (nat_lit 6379) ec64359_4088_1_250) (Nat.mul (nat_lit 4) ec64359_4088_1_342) (ec64359_4088_1_1250 q p ec64359_4088_1_109 ec64359_4088_1_250 (nat_lit 6379) (ec64359_4088_1_1243 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25564)) (ec64359_4088_1_1835 q p))) (ec64359_4088_1_1247 q p (ec64359_4088_1_664 q p) ec64359_4088_1_342 (nat_lit 4) (ec64359_4088_1_1240 q p ec64359_4088_1_82 (ec64359_4088_1_664 q p) (ec64359_4088_1_562 q p) (ec64359_4088_1_1689 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec64359_4088_1_2416 q p)

private theorem ec64359_4088_1_2468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_475 (ec64359_4088_1_1878 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_475 (ec64359_4088_1_72 q p) (ec64359_4088_1_1878 q p P) (ec64359_4088_1_2421 q p P)

private theorem ec64359_4088_1_2469 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.add ec64359_4088_1_298 ec64359_4088_1_389) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1273 q p ec64359_4088_1_153 (ec64359_4088_1_700 q p) ec64359_4088_1_298 ec64359_4088_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1257 q p) ec64359_4088_1_109 ec64359_4088_1_231 (nat_lit 6379) (ec64359_4088_1_1254 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26572)) (ec64359_4088_1_1812 q p))) (ec64359_4088_1_1271 q p (ec64359_4088_1_664 q p) ec64359_4088_1_361 (nat_lit 4) (ec64359_4088_1_1256 q p ec64359_4088_1_117 (ec64359_4088_1_664 q p) ec64359_4088_1_725 (ec64359_4088_1_1259 q p))) (ec64359_4088_1_2427 q p)

private theorem ec64359_4088_1_2471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) ec64359_4088_1_355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.add ec64359_4088_1_532 ec64359_4088_1_355) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1262 q p ec64359_4088_1_532 ec64359_4088_1_355 Bool.false Bool.true (ec64359_4088_1_2469 q p)

private theorem ec64359_4088_1_2497 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.add ec64359_4088_1_532 ec64359_4088_1_355) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_2471 q p (ec64359_4088_1_1268 q p ec64359_4088_1_297 Bool.true (nat_lit 6122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_1257 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_1257 q p)) (ec64359_4088_1_1848 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec64359_4088_1_2527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_461 (ec64359_4088_1_1860 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_461 (ec64359_4088_1_418 q p) (ec64359_4088_1_1860 q p P) (ec64359_4088_1_2468 q p P)

private theorem ec64359_4088_1_2561 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1257 q p) (Nat.add ec64359_4088_1_678 ec64359_4088_1_699) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1262 q p ec64359_4088_1_678 ec64359_4088_1_699 Bool.false Bool.true (ec64359_4088_1_1262 q p ec64359_4088_1_375 ec64359_4088_1_504 Bool.false Bool.false (ec64359_4088_1_1268 q p ec64359_4088_1_340 Bool.false (nat_lit 3) (ec64359_4088_1_1273 q p ec64359_4088_1_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_300 (nat_lit 0) (ec64359_4088_1_1254 q p ec64359_4088_1_36 ec64359_4088_1_169 ec64359_4088_1_240 (ec64359_4088_1_1768 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_1257 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec64359_4088_1_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec64359_4088_1_1268 q p ec64359_4088_1_472 Bool.false (nat_lit 255) (ec64359_4088_1_1273 q p ec64359_4088_1_403 ec64359_4088_1_109 ec64359_4088_1_348 ec64359_4088_1_257 (ec64359_4088_1_1254 q p ec64359_4088_1_61 ec64359_4088_1_403 ec64359_4088_1_445 (ec64359_4088_1_1698 q p)) (ec64359_4088_1_1848 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec64359_4088_1_403 ec64359_4088_1_109 ec64359_4088_1_523)))) (ec64359_4088_1_2497 q p)

private theorem ec64359_4088_1_2562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_439 (ec64359_4088_1_1850 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_439 ec64359_4088_1_560 (ec64359_4088_1_1850 q p P) (ec64359_4088_1_2527 q p P)

private theorem ec64359_4088_1_2590 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec64359_4088_1_521 (ec64359_4088_1_664 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26572) ec64359_4088_1_197 (ec64359_4088_1_1224 q p) (Nat.add ec64359_4088_1_678 ec64359_4088_1_699) ec64359_4088_1_521 (ec64359_4088_1_664 q p) (Nat.add ec64359_4088_1_316 ec64359_4088_1_373) (ec64359_4088_1_220 ec64359_4088_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1257 q p) ec64359_4088_1_169 ec64359_4088_1_428 ec64359_4088_1_316 ec64359_4088_1_373 (ec64359_4088_1_1256 q p ec64359_4088_1_36 ec64359_4088_1_169 ec64359_4088_1_240 (ec64359_4088_1_1768 q p)) (ec64359_4088_1_1271 q p ec64359_4088_1_403 ec64359_4088_1_334 (nat_lit 64) (ec64359_4088_1_1256 q p ec64359_4088_1_61 ec64359_4088_1_403 ec64359_4088_1_445 (ec64359_4088_1_1698 q p)))) (ec64359_4088_1_1254 q p ec64359_4088_1_117 (ec64359_4088_1_664 q p) ec64359_4088_1_725 (ec64359_4088_1_1259 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec64359_4088_1_2561 q p)

private theorem ec64359_4088_1_2604 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_411 (ec64359_4088_1_1846 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_411 ec64359_4088_1_55 (ec64359_4088_1_1846 q p P) (ec64359_4088_1_2562 q p P)

private theorem ec64359_4088_1_2640 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_379) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_379 (ec64359_4088_1_664 q p) (ec64359_4088_1_1837 q p P) (ec64359_4088_1_2604 q p P)

private theorem ec64359_4088_1_2642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_379 (ec64359_4088_1_1837 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_379 (ec64359_4088_1_664 q p) (ec64359_4088_1_1837 q p P) (ec64359_4088_1_2604 q p P)

private theorem ec64359_4088_1_2645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_628 q p) ec64359_4088_1_151 → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_628 q p) ec64359_4088_1_151) (ec64359_4088_1_664 q p) ec64359_4088_1_521 (ec64359_4088_1_67 (nat_lit 64) (ec64359_4088_1_628 q p) ec64359_4088_1_109 (ec64359_4088_1_148 (ec64359_4088_1_1032 q p) ec64359_4088_1_522 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_628 q p) (nat_lit 0) ec64359_4088_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_1107 q p)) (ec64359_4088_1_1111 q p ec64359_4088_1_20 (ec64359_4088_1_628 q p) (ec64359_4088_1_457 q p) (ec64359_4088_1_1112 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1107 q p) ec64359_4088_1_275 ec64359_4088_1_386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1107 q p) ec64359_4088_1_202 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_1107 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_395 q p) (nat_lit 0) ec64359_4088_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_1107 q p)) (ec64359_4088_1_1102 q p (nat_lit 1) (ec64359_4088_1_395 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec64359_4088_1_1619 q p)) (ec64359_4088_1_1974 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_1107 q p) (ec64359_4088_1_414 q p) (ec64359_4088_1_628 q p) ec64359_4088_1_180 ec64359_4088_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1107 q p) (ec64359_4088_1_395 q p) ec64359_4088_1_123 (nat_lit 2) (ec64359_4088_1_1111 q p (nat_lit 1) (ec64359_4088_1_395 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec64359_4088_1_1619 q p))) (ec64359_4088_1_1102 q p ec64359_4088_1_20 (ec64359_4088_1_628 q p) (ec64359_4088_1_457 q p) (ec64359_4088_1_1112 q p)) (ec64359_4088_1_1235 q p))))) (ec64359_4088_1_2590 q p)

private theorem ec64359_4088_1_2646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec64359_4088_1_151 (ec64359_4088_1_628 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_628 q p) ec64359_4088_1_151 (ec64359_4088_1_2645 q p)

private theorem ec64359_4088_1_2665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_944 q p) (Nat.add ec64359_4088_1_182 ec64359_4088_1_179) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_949 q p ec64359_4088_1_151 (ec64359_4088_1_628 q p) ec64359_4088_1_182 ec64359_4088_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_944 q p) ec64359_4088_1_109 ec64359_4088_1_118 (nat_lit 18446744073709551616) (ec64359_4088_1_930 q p (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec64359_4088_1_1589 q p))) (ec64359_4088_1_947 q p ec64359_4088_1_48 (ec64359_4088_1_628 q p) ec64359_4088_1_238 (ec64359_4088_1_936 q p)) (ec64359_4088_1_2646 q p)

private theorem ec64359_4088_1_2666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_944 q p) ec64359_4088_1_280 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_944 q p) (Nat.add ec64359_4088_1_383 ec64359_4088_1_280) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_944 q p) ec64359_4088_1_383 ec64359_4088_1_280 Bool.true Bool.true (ec64359_4088_1_2665 q p)

private theorem ec64359_4088_1_2671 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_613 P) ec64359_4088_1_1078 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P)) (Nat.add ec64359_4088_1_897 ec64359_4088_1_1078) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2012 q p P (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P) ec64359_4088_1_897 ec64359_4088_1_1078 (ec64359_4088_1_2640 q p P)

private theorem ec64359_4088_1_2678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_944 q p) (Nat.add ec64359_4088_1_383 ec64359_4088_1_280) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_2666 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_944 q p) ec64359_4088_1_185 Bool.true (nat_lit 18446744073709551614) (ec64359_4088_1_949 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_944 q p)) (ec64359_4088_1_1640 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec64359_4088_1_2692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1183 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_367) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_367 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1784 q p P) (ec64359_4088_1_2642 q p P)

private theorem ec64359_4088_1_2696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_367 (ec64359_4088_1_1784 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_367 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1784 q p P) (ec64359_4088_1_2642 q p P)

private theorem ec64359_4088_1_2699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec64359_4088_1_109 (ec64359_4088_1_628 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73786976294838206468) ec64359_4088_1_75 (ec64359_4088_1_876 q p) (Nat.add ec64359_4088_1_383 ec64359_4088_1_280) ec64359_4088_1_109 (ec64359_4088_1_628 q p) ec64359_4088_1_122 (ec64359_4088_1_92 ec64359_4088_1_48) (ec64359_4088_1_1640 q p) (ec64359_4088_1_930 q p ec64359_4088_1_48 (ec64359_4088_1_628 q p) ec64359_4088_1_238 (ec64359_4088_1_936 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec64359_4088_1_2678 q p)

private theorem ec64359_4088_1_2700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_628 q p) (ec64359_4088_1_593 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_628 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_593 P))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.true (ec64359_4088_1_628 q p) (ec64359_4088_1_593 P)).2 (ec64359_4088_1_2699 q p)

private theorem ec64359_4088_1_2729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_1180 q p P) ec64359_4088_1_1370 → @LE.le Real Real.instLE (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1180 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_885 ec64359_4088_1_1370) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2002 q p P (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1180 q p P) ec64359_4088_1_885 ec64359_4088_1_1370 (ec64359_4088_1_2692 q p P)

private theorem ec64359_4088_1_2730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_350 (ec64359_4088_1_1774 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_350 (ec64359_4088_1_420 q p) (ec64359_4088_1_1774 q p P) (ec64359_4088_1_2696 q p P)

private theorem ec64359_4088_1_2778 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_454 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_290 (ec64359_4088_1_454 q p) (ec64359_4088_1_1762 q p P) (ec64359_4088_1_2730 q p P)

private theorem ec64359_4088_1_2780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_290 (ec64359_4088_1_1762 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_290 (ec64359_4088_1_454 q p) (ec64359_4088_1_1762 q p P) (ec64359_4088_1_2730 q p P)

private theorem ec64359_4088_1_2821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_458 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_243) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_243 (ec64359_4088_1_458 q p) (ec64359_4088_1_1749 q p P) (ec64359_4088_1_2780 q p P)

private theorem ec64359_4088_1_2825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_243 (ec64359_4088_1_1749 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_243 (ec64359_4088_1_458 q p) (ec64359_4088_1_1749 q p P) (ec64359_4088_1_2780 q p P)

private theorem ec64359_4088_1_2838 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_454 q p) ec64359_4088_1_827 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_458 q p) (ec64359_4088_1_454 q p)) (Nat.add ec64359_4088_1_798 ec64359_4088_1_827) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2012 q p P (ec64359_4088_1_458 q p) (ec64359_4088_1_454 q p) ec64359_4088_1_798 ec64359_4088_1_827 (ec64359_4088_1_2821 q p P)

private theorem ec64359_4088_1_2856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_210 (ec64359_4088_1_1737 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_210 ec64359_4088_1_403 (ec64359_4088_1_1737 q p P) (ec64359_4088_1_2825 q p P)

private theorem ec64359_4088_1_2903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_112 (ec64359_4088_1_1646 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_112 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1646 q p P) (ec64359_4088_1_2856 q p P)

private theorem ec64359_4088_1_2945 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_766 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_68 (ec64359_4088_1_766 q p) (ec64359_4088_1_1611 q p P) (ec64359_4088_1_2903 q p P)

private theorem ec64359_4088_1_3003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_724 q p) ec64359_4088_1_1242 → @Eq Real (ec64359_4088_1_766 q p) (ec64359_4088_1_724 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_719 ec64359_4088_1_1242) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2013 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_724 q p) ec64359_4088_1_719 ec64359_4088_1_1242 (ec64359_4088_1_2945 q p P)

private theorem ec64359_4088_1_3110 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P)) (Nat.add ec64359_4088_1_897 ec64359_4088_1_1078) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2671 q p P (ec64359_4088_1_2321 q p P)

private theorem ec64359_4088_1_3411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_458 q p) (ec64359_4088_1_454 q p)) (Nat.add ec64359_4088_1_798 ec64359_4088_1_827) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2838 q p P (ec64359_4088_1_2778 q p P)

private theorem ec64359_4088_1_3430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1180 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_885 ec64359_4088_1_1370) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2729 q p P (ec64359_4088_1_3110 q p P)

private theorem ec64359_4088_1_3496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_885 ec64359_4088_1_1370) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3430 q p P (ec64359_4088_1_2700 q p P)

private theorem ec64359_4088_1_3502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_4088_1_1600) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1600 Bool.false (nat_lit 63) (ec64359_4088_1_3496 q p P)

private theorem ec64359_4088_1_3507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_766 q p) (ec64359_4088_1_724 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_719 ec64359_4088_1_1242) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3003 q p P (ec64359_4088_1_3411 q p P)

private theorem ec64359_4088_1_3529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_719 ec64359_4088_1_1242) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3507 q p P (ec64359_4088_1_2127 q p)

private theorem ec64359_4088_1_3537 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_4088_1_1514) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1514 Bool.false (nat_lit 63) (ec64359_4088_1_3529 q p P)

private theorem ec64359_4088_1_3547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1523 ec64359_4088_1_1606) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1523 ec64359_4088_1_1606 Bool.false Bool.false (ec64359_4088_1_3537 q p P)

private theorem ec64359_4088_1_3624_q846_oai :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1523 ec64359_4088_1_1606) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3547 q p P (ec64359_4088_1_3502 q p P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3624_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3624_q846_oai
