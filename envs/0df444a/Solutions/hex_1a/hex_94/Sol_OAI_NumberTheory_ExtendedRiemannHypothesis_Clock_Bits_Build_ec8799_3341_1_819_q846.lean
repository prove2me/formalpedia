-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_819_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:47:41.58853+00:00
-- url     : https://prove2.me/submissions/828e75ba-c49d-4ec5-86ff-847a2fd9f797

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
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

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

private theorem ec8799_2327_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_2327_1_279 p)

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

private theorem ec8799_2327_1_294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) ec8799_2327_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_12)) (Nat.mul n ec8799_2327_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_12 ec8799_2327_1_184

private theorem ec8799_2327_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_121 (ec8799_2327_1_275 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p)

private theorem ec8799_2327_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_120 (ec8799_2327_1_274 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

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

private theorem ec8799_2327_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_101 (ec8799_2327_1_262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p) (ec8799_2327_1_306 p)

private theorem ec8799_2327_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_99 (ec8799_2327_1_260 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p) (ec8799_2327_1_310 p)

private theorem ec8799_2327_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_93 (ec8799_2327_1_255 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p) (ec8799_2327_1_314 p)

private theorem ec8799_2327_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_89 (ec8799_2327_1_253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p) (ec8799_2327_1_319 p)

private theorem ec8799_2327_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_87 (ec8799_2327_1_247 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p) (ec8799_2327_1_322 p)

private theorem ec8799_2327_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) ec8799_2327_1_15 ec8799_2327_1_234 ec8799_2327_1_180 (ec8799_2327_1_290 p ec8799_2327_1_31 ec8799_2327_1_11 ec8799_2327_1_188 ec8799_2327_1_187 (ec8799_2327_1_294 p (nat_lit 6) (ec8799_2327_1_301 p)) (ec8799_2327_1_280 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))) (ec8799_2327_1_278 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p))

private theorem ec8799_2327_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_329 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec8799_2327_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_80 (ec8799_2327_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p) (ec8799_2327_1_328 p)

private theorem ec8799_2327_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_76 (ec8799_2327_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p) (ec8799_2327_1_332 p)

private theorem ec8799_2327_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_74 (ec8799_2327_1_225 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p) (ec8799_2327_1_336 p)

private theorem ec8799_2327_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_67 (ec8799_2327_1_201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p) (ec8799_2327_1_340 p)

private theorem ec8799_2327_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_63 ec8799_2327_1_162 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162 (ec8799_2327_1_349 p)

private theorem ec8799_2327_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_40 ec8799_2327_1_112 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90)) (Nat.mul (nat_lit 594) ec8799_2327_1_135) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_90 ec8799_2327_1_135 (nat_lit 594) (ec8799_2327_1_361 p)

private theorem ec8799_2327_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14)) (Nat.mul (nat_lit 6) ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_292 p (nat_lit 6) (ec8799_2327_1_366 p)

private theorem ec8799_2327_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) (Nat.mul (nat_lit 256) ec8799_2327_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_289 p ec8799_2327_1_14 ec8799_2327_1_131 (nat_lit 256) (ec8799_2327_1_364 p)

private theorem ec8799_2327_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_137 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_141 ec8799_2327_1_137 (ec8799_2327_1_368 p)

private theorem ec8799_2327_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_11 ec8799_2327_1_185 → @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) ec8799_2327_1_11 ec8799_2327_1_134 ec8799_2327_1_185 (ec8799_2327_1_373 p)

private theorem ec8799_2327_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_382 p (ec8799_2327_1_278 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))

private theorem ec8799_2327_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec8799_2327_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_376 p (ec8799_2327_1_375 p)

private theorem ec8799_2327_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_435 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_3341_1_1 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec8799_3341_1_21 :
    ∀ (X : Type) (ec_h0 : Fintype X), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_7 X ec_h0)) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec8799_3341_1_7 X ec_h0)).1

private theorem ec8799_3341_1_23 :
    ∀ (C : Nat), @Eq Real (ec8799_3341_1_15 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_15 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3341_1_15 C)

private theorem ec8799_3341_1_27 :
    ∀ (n : Nat), @Eq Real (ec8799_3341_1_17 n) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3341_1_17 n)

private theorem ec8799_3341_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec8799_3341_1_28) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec8799_3341_1_28 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_3341_1_28

private theorem ec8799_3341_1_43 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec8799_3341_1_2 Bit ec_h1) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_2 Bit ec_h1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec8799_3341_1_2 Bit ec_h1) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec8799_3341_1_46 :
    ∀ (n : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3341_1_17 n)

private theorem ec8799_3341_1_56 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (ec8799_3341_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_3341_1_26 p)

private theorem ec8799_3341_1_57 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_25 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LE.le Real Real.instLE (ec8799_3341_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec8799_3341_1_25 p)

private theorem ec8799_3341_1_64 :
    ∀ (X : Type) (ec_h0 : Fintype X) (y a b c : Real), @Eq Real (ec8799_3341_1_38 X ec_h0) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) c :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3341_1_38 X ec_h0)

private theorem ec8799_3341_1_69 :
    ∀ (X : Type) (ec_h0 : Fintype X) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) c) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3341_1_38 X ec_h0)

private theorem ec8799_3341_1_75 :
    ∀ (X : Type) (ec_h0 : Fintype X), @Eq Real (ec8799_3341_1_38 X ec_h0) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3341_1_38 X ec_h0)

private theorem ec8799_3341_1_76 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y a b c : Real), @Eq Real (ec8799_3341_1_61 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_61 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3341_1_61 p)

private theorem ec8799_3341_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_61 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_61 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_3341_1_61 p)

private theorem ec8799_3341_1_80 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_3341_1_61 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_61 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3341_1_61 p)

private theorem ec8799_3341_1_84 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec8799_3341_1_85 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_3341_1_32)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec8799_3341_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_1 p ec8799_3341_1_32

private theorem ec8799_3341_1_87 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec8799_3341_1_88 :
    ∀ (X : Type) (ec_h0 : Fintype X) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3341_1_38 X ec_h0)

private theorem ec8799_3341_1_108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec8799_3341_1_28) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec8799_3341_1_28 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec8799_3341_1_127 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec8799_3341_1_128 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_3341_1_130 :
    ∀ (X : Type) (ec_h0 : Fintype X) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec8799_3341_1_41 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) ec8799_3341_1_41) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) c) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_69 X ec_h0 ec8799_3341_1_41

private theorem ec8799_3341_1_139 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n (ec8799_3341_1_126 Bit ec_h1 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_126 Bit ec_h1 p))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul n (ec8799_3341_1_126 Bit ec_h1 p)

private theorem ec8799_3341_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) ec8799_3341_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) ec8799_3341_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_3341_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (ec8799_3341_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) ec8799_3341_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_3341_1_56 p ec8799_3341_1_32 ((by decide +kernel))).2

private theorem ec8799_3341_1_145 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_3341_1_141 Bit ec_h1 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_141 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3341_1_141 Bit ec_h1 p)

private theorem ec8799_3341_1_147 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (ec8799_3341_1_51 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_51 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_51 Bit ec_h1) → @LE.le Real Real.instLE (ec8799_3341_1_51 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (ec8799_3341_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_51 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_51 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)).2.2.2.2.2.2

private theorem ec8799_3341_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_26 p) ec8799_3341_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_3341_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_3341_1_144 p).2.1

private theorem ec8799_3341_1_163 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3341_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec8799_3341_1_82 Bool.false (nat_lit 1000000) (nat_lit 1) ec8799_3341_1_42

private theorem ec8799_3341_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_170 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec8799_3341_1_170 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec8799_3341_1_170 p)

private theorem ec8799_3341_1_177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec8799_3341_1_170 p)) (ec8799_3341_1_170 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_3341_1_170 p)

private theorem ec8799_3341_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_3341_1_184 p) (ec8799_3341_1_184 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3341_1_184 p)

private theorem ec8799_3341_1_189 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_141 Bit ec_h1 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_141 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_141 Bit ec_h1 p) → @LE.le Real Real.instLE (ec8799_3341_1_141 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_141 Bit ec_h1 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_141 Bit ec_h1 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ (ec8799_3341_1_46 n (ec8799_3341_1_141 Bit ec_h1 p)).2.2.2.2.2.2

private theorem ec8799_3341_1_190 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec8799_3341_1_7 X ec_h0) (ec8799_3341_1_172 Bit ec_h1 p n))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_7 X ec_h0)) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_172 Bit ec_h1 p n))) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec8799_3341_1_7 X ec_h0) (ec8799_3341_1_172 Bit ec_h1 p n)

private theorem ec8799_3341_1_198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160 ec8799_3341_1_22 ec8799_3341_1_160 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160

private theorem ec8799_3341_1_199 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160

private theorem ec8799_3341_1_204 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160

private theorem ec8799_3341_1_205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec8799_3341_1_168 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_3341_1_168 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1

private theorem ec8799_3341_1_215 :
    ∀ (C : Nat), @Eq Real (ec8799_3341_1_210 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_210 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_3341_1_210 C)

private theorem ec8799_3341_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat), @Eq Real (ec8799_3341_1_216 p C) (ec8799_3341_1_216 p C) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3341_1_216 p C)

private theorem ec8799_3341_1_220 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191

private theorem ec8799_3341_1_222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191 ec8799_3341_1_37 ec8799_3341_1_191 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191

private theorem ec8799_3341_1_223 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191

private theorem ec8799_3341_1_226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_197 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_25 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec8799_3341_1_197 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LE.le Real Real.instLE (ec8799_3341_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_197 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3341_1_57 p (ec8799_3341_1_197 C)

private theorem ec8799_3341_1_228 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec8799_3341_1_179) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec8799_3341_1_41)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_3341_1_179 ec8799_3341_1_41 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec8799_3341_1_229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_197 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_25 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec8799_3341_1_197 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_25 p) → @LE.le Real Real.instLE (ec8799_3341_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_197 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_3341_1_25 p) (ec8799_3341_1_197 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ (ec8799_3341_1_226 p C).2

private theorem ec8799_3341_1_232 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_188 Bit ec_h1 p n) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_188 Bit ec_h1 p n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_188 Bit ec_h1 p n) → @LE.le Real Real.instLE (ec8799_3341_1_188 Bit ec_h1 p n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_188 Bit ec_h1 p n)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_188 Bit ec_h1 p n)))))))) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ (ec8799_3341_1_88 X ec_h0 (ec8799_3341_1_188 Bit ec_h1 p n)).2.2.2.2.2.2

private theorem ec8799_3341_1_243 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213

private theorem ec8799_3341_1_244 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213

private theorem ec8799_3341_1_245 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 ec8799_3341_1_59 ec8799_3341_1_213 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213

private theorem ec8799_3341_1_246 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213

private theorem ec8799_3341_1_248 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_3341_1_242 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_3341_1_242 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_3341_1_242 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_3341_1_242

private theorem ec8799_3341_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_3341_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_3341_1_242

private theorem ec8799_3341_1_259 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236

private theorem ec8799_3341_1_260 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236

private theorem ec8799_3341_1_262 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236 ec8799_3341_1_35 ec8799_3341_1_236 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236

private theorem ec8799_3341_1_267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat), @Eq Real (ec8799_3341_1_265 p C) (ec8799_3341_1_265 p C) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3341_1_265 p C)

private theorem ec8799_3341_1_270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LT.lt Real Real.instLT (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_46 n (ec8799_3341_1_258 p C)

private theorem ec8799_3341_1_271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p)

private theorem ec8799_3341_1_272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p)

private theorem ec8799_3341_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p) ec8799_3341_1_33 (ec8799_3341_1_253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p)

private theorem ec8799_3341_1_276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ (ec8799_3341_1_270 p C n).2.2.2.2

private theorem ec8799_3341_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_181 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3341_1_180 p) (ec8799_3341_1_181 p) (ec8799_3341_1_85 p)

private theorem ec8799_3341_1_293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160 ec8799_3341_1_11 ec8799_3341_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160 ec8799_3341_1_11 ec8799_3341_1_19 ec8799_3341_1_101 ec8799_3341_1_198

private theorem ec8799_3341_1_320 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191 ec8799_3341_1_8 ec8799_3341_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191 ec8799_3341_1_8 ec8799_3341_1_82 ec8799_3341_1_117 ec8799_3341_1_222

private theorem ec8799_3341_1_327 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_179 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_41 ec8799_3341_1_179 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec8799_3341_1_179 ec8799_3341_1_41 ec8799_3341_1_228)

private theorem ec8799_3341_1_334 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) ec8799_3341_1_41) (ec8799_3341_1_211 Bit ec_h1 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_211 Bit ec_h1 p)) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3341_1_17 n) ec8799_3341_1_41 (ec8799_3341_1_211 Bit ec_h1 p) (ec8799_3341_1_211 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_3341_1_211 Bit ec_h1 p))

private theorem ec8799_3341_1_344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 ec8799_3341_1_30 ec8799_3341_1_158 :=
  ec8799_3341_1_246 ec8799_3341_1_30 ec8799_3341_1_19 ec8799_3341_1_158 ec8799_3341_1_245

private theorem ec8799_3341_1_362 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236 ec8799_3341_1_12 ec8799_3341_1_207 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236 ec8799_3341_1_12 ec8799_3341_1_18 ec8799_3341_1_207 ec8799_3341_1_262

private theorem ec8799_3341_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p) ec8799_3341_1_10 (ec8799_3341_1_212 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p) ec8799_3341_1_10 (ec8799_3341_1_73 p) (ec8799_3341_1_212 p) (ec8799_3341_1_273 p)

private theorem ec8799_3341_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 ec8799_3341_1_6 ec8799_3341_1_94 :=
  ec8799_3341_1_246 ec8799_3341_1_6 ec8799_3341_1_20 ec8799_3341_1_94 ec8799_3341_1_344

private theorem ec8799_3341_1_480 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec8799_3341_1_37 ec8799_3341_1_191 (Nat.add ec8799_3341_1_125 ec8799_3341_1_169) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_82 (nat_lit 0) (ec8799_3341_1_44 ec8799_3341_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_3341_1_219) (ec8799_3341_1_223 ec8799_3341_1_8 ec8799_3341_1_82 ec8799_3341_1_117 ec8799_3341_1_222) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_3341_1_219 ec8799_3341_1_125 ec8799_3341_1_169 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_3341_1_219 ec8799_3341_1_90 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_3341_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_41 (nat_lit 0) ec8799_3341_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_3341_1_219) (ec8799_3341_1_220 (nat_lit 1) ec8799_3341_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_3341_1_320) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_3341_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_3341_1_41) ec8799_3341_1_82 ec8799_3341_1_92 ec8799_3341_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_3341_1_219 ec8799_3341_1_41 ec8799_3341_1_72 (nat_lit 1000000) (ec8799_3341_1_223 (nat_lit 1) ec8799_3341_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_3341_1_320)) (ec8799_3341_1_220 ec8799_3341_1_8 ec8799_3341_1_82 ec8799_3341_1_117 ec8799_3341_1_222) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_3341_1_82 ec8799_3341_1_41 Bool.false (nat_lit 1000000) (nat_lit 0) ec8799_3341_1_42)))

private theorem ec8799_3341_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3341_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_29 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec8799_3341_1_82 (ec8799_3341_1_29 p) (ec8799_3341_1_108 p) ec8799_3341_1_480

private theorem ec8799_3341_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_29 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_82 (ec8799_3341_1_29 p) ec8799_3341_1_480 (ec8799_3341_1_108 p)

private theorem ec8799_3341_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3341_1_29 p) (ec8799_3341_1_26 p) (ec8799_3341_1_84 p) (ec8799_3341_1_483 p)

private theorem ec8799_3341_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_180 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_181 p) (ec8799_3341_1_180 p) ((ec8799_3341_1_144 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_29 p) (ec8799_3341_1_26 p) (ec8799_3341_1_483 p) (ec8799_3341_1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec8799_3341_1_180 p) (ec8799_3341_1_181 p) (ec8799_3341_1_85 p))

private theorem ec8799_3341_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_25 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3341_1_180 p) (ec8799_3341_1_25 p) (ec8799_3341_1_205 p) (ec8799_3341_1_487 p)

private theorem ec8799_3341_1_503 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_505 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 d) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_506 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 d) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_507 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) d t :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_508 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add k l) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_509 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_510 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_511 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add k l) (Bool.or s t) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_512 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add k l) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_513 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_514 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add k l) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_515 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add k l) Bool.true :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_516 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_517 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_518 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_523 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_290 (ec8799_3341_1_501 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_290 (ec8799_3341_1_184 p) (ec8799_3341_1_501 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_503 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_524 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_288 (ec8799_3341_1_500 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_288 (ec8799_3341_1_216 p C) (ec8799_3341_1_500 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_523 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_525 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec8799_3341_1_216 p C))) (Nat.mul (nat_lit 100) ec8799_3341_1_373) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_516 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_216 p C) ec8799_3341_1_373 (nat_lit 100) (ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_288 (ec8799_3341_1_216 p C) (ec8799_3341_1_500 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_523 X Bit ec_h0 ec_h1 p C n))

private theorem ec8799_3341_1_526 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_265 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_287) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_287 (ec8799_3341_1_265 p C) (ec8799_3341_1_498 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_524 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_527 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_287 (ec8799_3341_1_498 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_287 (ec8799_3341_1_265 p C) (ec8799_3341_1_498 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_524 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_528 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_265 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_287) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_287 (ec8799_3341_1_265 p C) (ec8799_3341_1_498 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_524 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_529 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_265 p C) ec8799_3341_1_371 → @Eq Real (ec8799_3341_1_265 p C) (ec8799_3341_1_227 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_375 ec8799_3341_1_371) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_227 p C) (ec8799_3341_1_265 p C) ec8799_3341_1_375 ec8799_3341_1_371 (ec8799_3341_1_525 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_530 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_257 p C) ec8799_3341_1_351 → @Eq Real (ec8799_3341_1_257 p C) (ec8799_3341_1_265 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_370 ec8799_3341_1_351) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_265 p C) (ec8799_3341_1_257 p C) ec8799_3341_1_370 ec8799_3341_1_351 (ec8799_3341_1_528 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_531 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_89 Bit ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_286) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_286 (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_497 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_527 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_532 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_89 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_286) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_286 (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_497 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_527 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_533 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_286 (ec8799_3341_1_497 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_286 (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_497 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_527 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_534 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_73 p) ec8799_3341_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p)) (Nat.add ec8799_3341_1_369 ec8799_3341_1_338) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_513 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p) ec8799_3341_1_369 ec8799_3341_1_338 (ec8799_3341_1_531 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_535 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_195 p) ec8799_3341_1_318 → @LE.le Real Real.instLE (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_195 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_368 ec8799_3341_1_318) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_195 p) ec8799_3341_1_368 ec8799_3341_1_318 (ec8799_3341_1_532 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_536 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_174 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_284) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_284 (ec8799_3341_1_174 Bit ec_h1 p) (ec8799_3341_1_495 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_533 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_537 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_284 (ec8799_3341_1_495 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_284 (ec8799_3341_1_174 Bit ec_h1 p) (ec8799_3341_1_495 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_533 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_538 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_174 Bit ec_h1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_284) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_284 (ec8799_3341_1_174 Bit ec_h1 p) (ec8799_3341_1_495 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_533 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_539 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p)) ec8799_3341_1_423 → @Eq Real (ec8799_3341_1_174 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_367 ec8799_3341_1_423) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_174 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p)) ec8799_3341_1_367 ec8799_3341_1_423 (ec8799_3341_1_538 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_540 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_151 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_279) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_279 (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_494 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_537 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_541 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_279 (ec8799_3341_1_494 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_279 (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_494 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_537 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_542 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_151 Bit ec_h1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_279) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_279 (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_494 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_537 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_543 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_174 Bit ec_h1 p) ec8799_3341_1_366 → @Eq Real (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_174 Bit ec_h1 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_364 ec8799_3341_1_366) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_174 Bit ec_h1 p) ec8799_3341_1_364 ec8799_3341_1_366 (ec8799_3341_1_542 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_544 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_209 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_277) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_277 (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_493 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_541 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_545 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_277 (ec8799_3341_1_493 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_277 (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_493 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_541 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_546 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_209 Bit ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_277) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_277 (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_493 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_541 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_547 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_265 p C) (ec8799_3341_1_227 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_375 ec8799_3341_1_371) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_529 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_526 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_548 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_375 ec8799_3341_1_371) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_547 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_78 p (ec8799_3341_1_221 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec8799_3341_1_146 C)) (ec8799_3341_1_265 p C) (ec8799_3341_1_227 p C) (ec8799_3341_1_267 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec8799_3341_1_61 p) (nat_lit 100) (ec8799_3341_1_146 C) (ec8799_3341_1_216 p C) (ec8799_3341_1_218 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec8799_3341_1_221 C) (ec8799_3341_1_146 C) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec8799_3341_1_83 (ec8799_3341_1_146 C) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_3341_1_24))))

private theorem ec8799_3341_1_549 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_67 n (ec8799_3341_1_151 Bit ec_h1 p)) ec8799_3341_1_419 → @Eq Real (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_67 n (ec8799_3341_1_151 Bit ec_h1 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_361 ec8799_3341_1_419) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_67 n (ec8799_3341_1_151 Bit ec_h1 p)) ec8799_3341_1_361 ec8799_3341_1_419 (ec8799_3341_1_546 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_550 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_434) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_434 Bool.false (nat_lit 31) (ec8799_3341_1_548 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_551 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_275 (ec8799_3341_1_490 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_275 (ec8799_3341_1_61 p) (ec8799_3341_1_490 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_545 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_552 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_61 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_275) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_275 (ec8799_3341_1_61 p) (ec8799_3341_1_490 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_545 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_553 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_275) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_275 (ec8799_3341_1_61 p) (ec8799_3341_1_490 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_545 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_554 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_184 p) ec8799_3341_1_374 → @Eq Real (ec8799_3341_1_184 p) (ec8799_3341_1_61 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_359 ec8799_3341_1_374) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_61 p) (ec8799_3341_1_184 p) ec8799_3341_1_359 ec8799_3341_1_374 (ec8799_3341_1_552 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_555 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_435 ec8799_3341_1_454) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_435 ec8799_3341_1_454 Bool.false Bool.false (ec8799_3341_1_550 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_556 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_268 (ec8799_3341_1_488 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_268 (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_488 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_551 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_557 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_201 Bit ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_268) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_268 (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_488 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_551 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_558 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_201 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_268) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_268 (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_488 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_551 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_559 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_209 Bit ec_h1 p n) ec8799_3341_1_363 → @Eq Real (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_209 Bit ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_357 ec8799_3341_1_363) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_209 Bit ec_h1 p n) ec8799_3341_1_357 ec8799_3341_1_363 (ec8799_3341_1_557 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_560 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_266 (ec8799_3341_1_486 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_266 (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_486 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_556 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_561 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_86 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_266) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_266 (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_486 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_556 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_562 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_86 X ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_266) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_266 (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_486 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_556 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_563 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_184 p) (ec8799_3341_1_61 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_359 ec8799_3341_1_374) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_554 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_290 (ec8799_3341_1_184 p) (ec8799_3341_1_501 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_503 X Bit ec_h0 ec_h1 p C n))

private theorem ec8799_3341_1_564 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_359 ec8799_3341_1_374) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_563 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_78 p ec8799_3341_1_81 ec8799_3341_1_41 (ec8799_3341_1_184 p) (ec8799_3341_1_61 p) (ec8799_3341_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_3341_1_170 p) (ec8799_3341_1_61 p) (ec8799_3341_1_170 p) (ec8799_3341_1_76 p ec8799_3341_1_41 (ec8799_3341_1_170 p) ec8799_3341_1_41 (ec8799_3341_1_170 p) (ec8799_3341_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec8799_3341_1_41) (ec8799_3341_1_175 p)) (ec8799_3341_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_3341_1_81 ec8799_3341_1_41 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_3341_1_34)))

private theorem ec8799_3341_1_565 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_173 p C) ec8799_3341_1_315 → @LE.le Real Real.instLE (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_173 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_355 ec8799_3341_1_315) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_173 p C) ec8799_3341_1_355 ec8799_3341_1_315 (ec8799_3341_1_561 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_566 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_201 Bit ec_h1 p n) ec8799_3341_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n)) (Nat.add ec8799_3341_1_356 ec8799_3341_1_358) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_513 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n) ec8799_3341_1_356 ec8799_3341_1_358 (ec8799_3341_1_562 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_567 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_263) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_263 (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_484 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_560 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_568 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_263 (ec8799_3341_1_484 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_263 (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_484 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_560 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_569 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_263) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_263 (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_484 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_560 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_570 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 3199)) ec8799_3341_1_432) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_432 Bool.false (nat_lit 3199) (ec8799_3341_1_564 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_571 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n)) ec8799_3341_1_424 → @Eq Real (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_354 ec8799_3341_1_424) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n)) ec8799_3341_1_354 ec8799_3341_1_424 (ec8799_3341_1_569 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_572 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_257 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_254) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_254 (ec8799_3341_1_257 p C) (ec8799_3341_1_478 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_568 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_573 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_254 (ec8799_3341_1_478 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_254 (ec8799_3341_1_257 p C) (ec8799_3341_1_478 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_568 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_574 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_257 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_254) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_254 (ec8799_3341_1_257 p C) (ec8799_3341_1_478 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_568 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_575 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_433 ec8799_3341_1_382) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_433 ec8799_3341_1_382 Bool.false Bool.false (ec8799_3341_1_570 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_576 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_264 p C) ec8799_3341_1_331 → @Eq Real (ec8799_3341_1_264 p C) (ec8799_3341_1_257 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_350 ec8799_3341_1_331) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_257 p C) (ec8799_3341_1_264 p C) ec8799_3341_1_350 ec8799_3341_1_331 (ec8799_3341_1_574 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_577 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_249) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_249 (ec8799_3341_1_193 p) (ec8799_3341_1_475 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_573 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_578 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_249) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_249 (ec8799_3341_1_193 p) (ec8799_3341_1_475 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_573 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_579 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_249 (ec8799_3341_1_475 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_249 (ec8799_3341_1_193 p) (ec8799_3341_1_475 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_573 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_580 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_174 Bit ec_h1 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_364 ec8799_3341_1_366) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_543 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_536 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_581 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_364 ec8799_3341_1_366) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_580 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3341_1_141 Bit ec_h1 p) (ec8799_3341_1_157 Bit ec_h1 p) (ec8799_3341_1_43 Bit ec_h1 p))

private theorem ec8799_3341_1_582 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3341_1_73 p)) ec8799_3341_1_340 → @Eq Real (ec8799_3341_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3341_1_73 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_347 ec8799_3341_1_340) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3341_1_73 p)) ec8799_3341_1_347 ec8799_3341_1_340 (ec8799_3341_1_578 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_583 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_238 (ec8799_3341_1_473 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_238 (ec8799_3341_1_161 p C) (ec8799_3341_1_473 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_579 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_584 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_161 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_238) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_238 (ec8799_3341_1_161 p C) (ec8799_3341_1_473 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_579 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_585 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_161 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_238) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_238 (ec8799_3341_1_161 p C) (ec8799_3341_1_473 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_579 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_586 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_430) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_430 Bool.false (nat_lit 31) (ec8799_3341_1_581 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_587 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_184 p)) ec8799_3341_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_161 p C) (ec8799_3341_1_184 p))) (Nat.add ec8799_3341_1_345 ec8799_3341_1_376) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_509 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_161 p C) (ec8799_3341_1_184 p) ec8799_3341_1_345 ec8799_3341_1_376 (ec8799_3341_1_584 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_588 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_171 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_235) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_235 (ec8799_3341_1_171 p C) (ec8799_3341_1_471 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_583 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_589 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_235 (ec8799_3341_1_471 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_235 (ec8799_3341_1_171 p C) (ec8799_3341_1_471 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_583 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_590 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_171 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_235) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_235 (ec8799_3341_1_171 p C) (ec8799_3341_1_471 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_583 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_591 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_431 ec8799_3341_1_429) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_431 ec8799_3341_1_429 Bool.false Bool.false (ec8799_3341_1_586 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_592 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_161 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add (nat_lit 0) ec8799_3341_1_346) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_161 p C) (nat_lit 0) ec8799_3341_1_346 (ec8799_3341_1_518 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_585 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_593 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_161 p C) ec8799_3341_1_346 → @Eq Real (ec8799_3341_1_171 p C) (ec8799_3341_1_161 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_339 ec8799_3341_1_346) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_171 p C) (ec8799_3341_1_161 p C) ec8799_3341_1_339 ec8799_3341_1_346 (ec8799_3341_1_588 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_594 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_73 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_230) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_230 (ec8799_3341_1_73 p) (ec8799_3341_1_468 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_589 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_595 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_230) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_230 (ec8799_3341_1_73 p) (ec8799_3341_1_468 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_589 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_596 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_230 (ec8799_3341_1_468 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_230 (ec8799_3341_1_73 p) (ec8799_3341_1_468 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_589 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_597 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3341_1_73 p)) (Nat.mul (nat_lit 3) ec8799_3341_1_338) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_510 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_73 p) ec8799_3341_1_338 (nat_lit 3) (ec8799_3341_1_594 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_598 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3341_1_73 p))) (Nat.mul (nat_lit 500) ec8799_3341_1_337) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_516 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_73 p) ec8799_3341_1_337 (nat_lit 500) (ec8799_3341_1_595 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_599 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_192 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_224) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_224 (ec8799_3341_1_192 p) (ec8799_3341_1_466 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_596 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_600 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_224 (ec8799_3341_1_466 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_224 (ec8799_3341_1_192 p) (ec8799_3341_1_466 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_596 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_601 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_192 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_224) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_224 (ec8799_3341_1_192 p) (ec8799_3341_1_466 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_596 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_602 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_161 p C) (ec8799_3341_1_184 p))) (Nat.add ec8799_3341_1_345 ec8799_3341_1_376) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_587 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_290 (ec8799_3341_1_184 p) (ec8799_3341_1_501 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_503 X Bit ec_h0 ec_h1 p C n))

private theorem ec8799_3341_1_603 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_192 p) ec8799_3341_1_335 → @Eq Real (ec8799_3341_1_192 p) (ec8799_3341_1_99 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_341 ec8799_3341_1_335) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_99 p) (ec8799_3341_1_192 p) ec8799_3341_1_341 ec8799_3341_1_335 (ec8799_3341_1_598 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_604 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_257 p C) (ec8799_3341_1_265 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_370 ec8799_3341_1_351) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_530 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_572 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_605 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_196 p) ec8799_3341_1_314 → @Eq Real (ec8799_3341_1_196 p) (ec8799_3341_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_336 ec8799_3341_1_314) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_192 p) (ec8799_3341_1_196 p) ec8799_3341_1_336 ec8799_3341_1_314 (ec8799_3341_1_601 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_606 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_214 (ec8799_3341_1_465 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_214 ec8799_3341_1_19 (ec8799_3341_1_465 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_600 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_607 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_214) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_214 ec8799_3341_1_19 (ec8799_3341_1_465 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_600 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_608 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_214) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_214 ec8799_3341_1_19 (ec8799_3341_1_465 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_600 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_609 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_216 p C) ec8799_3341_1_372 → @Eq Real (ec8799_3341_1_216 p C) (ec8799_3341_1_255 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_426 ec8799_3341_1_372) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_255 p C) (ec8799_3341_1_216 p C) ec8799_3341_1_426 ec8799_3341_1_372 (ec8799_3341_1_602 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_610 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_370 ec8799_3341_1_351) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_604 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_78 p (ec8799_3341_1_210 C) (ec8799_3341_1_221 C) (ec8799_3341_1_257 p C) (ec8799_3341_1_265 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_3341_1_135 p (ec8799_3341_1_210 C)) (ec8799_3341_1_257 p C) (ec8799_3341_1_285 p C) (ec8799_3341_1_76 p (ec8799_3341_1_210 C) (ec8799_3341_1_170 p) (ec8799_3341_1_252 C) (ec8799_3341_1_285 p C) (ec8799_3341_1_80 p) (ec8799_3341_1_215 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec8799_3341_1_210 C) (ec8799_3341_1_170 p) ec8799_3341_1_41 (ec8799_3341_1_170 p) (ec8799_3341_1_175 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3341_1_210 C) (ec8799_3341_1_61 p) (ec8799_3341_1_252 C) (ec8799_3341_1_170 p) (ec8799_3341_1_285 p C) (ec8799_3341_1_215 C) (ec8799_3341_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3341_1_210 C) ec8799_3341_1_41 (ec8799_3341_1_170 p) (ec8799_3341_1_170 p) (ec8799_3341_1_177 p)))) (ec8799_3341_1_267 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec8799_3341_1_24 (ec8799_3341_1_129 C)))

private theorem ec8799_3341_1_611 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_264 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_208) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_208 (ec8799_3341_1_264 p C) (ec8799_3341_1_459 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_606 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_612 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_264 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_208) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_208 (ec8799_3341_1_264 p C) (ec8799_3341_1_459 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_606 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_613 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_208 (ec8799_3341_1_459 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_208 (ec8799_3341_1_264 p C) (ec8799_3341_1_459 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_606 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_614 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add (nat_lit 0) ec8799_3341_1_346) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_592 X Bit ec_h0 ec_h1 p C n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3341_1_15 C) (ec8799_3341_1_61 p)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_196 p) (ec8799_3341_1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_192 p) (ec8799_3341_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2004) ec8799_3341_1_33 (ec8799_3341_1_253 p) (Nat.add ec8799_3341_1_137 ec8799_3341_1_166) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_192 p) (nat_lit 0) (ec8799_3341_1_47 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_3341_1_269 p)) (ec8799_3341_1_272 p (nat_lit 1) (ec8799_3341_1_192 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004)) (ec8799_3341_1_377 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_3341_1_269 p) ec8799_3341_1_137 ec8799_3341_1_166 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_3341_1_269 p) ec8799_3341_1_113 Bool.true (nat_lit 499) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_3341_1_269 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_73 p) (nat_lit 0) ec8799_3341_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_3341_1_269 p)) (ec8799_3341_1_271 p ec8799_3341_1_10 (ec8799_3341_1_73 p) (ec8799_3341_1_212 p) (ec8799_3341_1_273 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_74 p) (ec8799_3341_1_73 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_107 (ec8799_3341_1_74 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_20 ec8799_3341_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 32) ec8799_3341_1_59 ec8799_3341_1_213 (Nat.add ec8799_3341_1_138 ec8799_3341_1_280) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_20 (nat_lit 0) (ec8799_3341_1_79 ec8799_3341_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_3341_1_242) (ec8799_3341_1_243 ec8799_3341_1_6 ec8799_3341_1_20 ec8799_3341_1_94 ec8799_3341_1_344) (nat_lit 0) ((by decide +kernel)) (ec8799_3341_1_248 ec8799_3341_1_138 ec8799_3341_1_280 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_3341_1_242 ec8799_3341_1_110 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_3341_1_242 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_16 (nat_lit 0) ec8799_3341_1_98 ec8799_3341_1_250 (ec8799_3341_1_244 (nat_lit 1) ec8799_3341_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) ec8799_3341_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_179 ec8799_3341_1_16 ec8799_3341_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec8799_3341_1_16 ec8799_3341_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec8799_3341_1_248 ec8799_3341_1_143 ec8799_3341_1_240 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_3341_1_242 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_19 (nat_lit 0) ec8799_3341_1_133 ec8799_3341_1_250 (ec8799_3341_1_244 ec8799_3341_1_30 ec8799_3341_1_19 ec8799_3341_1_158 ec8799_3341_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28) ec8799_3341_1_22 ec8799_3341_1_160 (Nat.add ec8799_3341_1_122 ec8799_3341_1_164) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_19 (nat_lit 0) (ec8799_3341_1_52 ec8799_3341_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_3341_1_202) (ec8799_3341_1_199 ec8799_3341_1_11 ec8799_3341_1_19 ec8799_3341_1_101 ec8799_3341_1_198) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_3341_1_202 ec8799_3341_1_122 ec8799_3341_1_164 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_3341_1_202 ec8799_3341_1_91 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_3341_1_202 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_18 (nat_lit 0) ec8799_3341_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_3341_1_202) (ec8799_3341_1_204 (nat_lit 1) ec8799_3341_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec8799_3341_1_293) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec8799_3341_1_35 ec8799_3341_1_236 (Nat.add ec8799_3341_1_124 ec8799_3341_1_178) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_18 (nat_lit 0) (ec8799_3341_1_48 ec8799_3341_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_3341_1_261) (ec8799_3341_1_259 ec8799_3341_1_12 ec8799_3341_1_18 ec8799_3341_1_207 ec8799_3341_1_262) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_3341_1_261 ec8799_3341_1_124 ec8799_3341_1_178 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_3341_1_261 ec8799_3341_1_97 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_3341_1_261 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_179 (nat_lit 0) ec8799_3341_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_3341_1_261) (ec8799_3341_1_260 (nat_lit 1) ec8799_3341_1_179 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec8799_3341_1_362) ec8799_3341_1_327)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_3341_1_261 ec8799_3341_1_186 ec8799_3341_1_55 ec8799_3341_1_100 ec8799_3341_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_3341_1_261 ec8799_3341_1_179 ec8799_3341_1_68 (nat_lit 594) (ec8799_3341_1_259 (nat_lit 1) ec8799_3341_1_179 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec8799_3341_1_362)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_3341_1_261 ec8799_3341_1_18 ec8799_3341_1_103 (nat_lit 256) (ec8799_3341_1_260 ec8799_3341_1_12 ec8799_3341_1_18 ec8799_3341_1_207 ec8799_3341_1_262)) ec8799_3341_1_128))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_3341_1_202 ec8799_3341_1_39 ec8799_3341_1_19 ec8799_3341_1_105 ec8799_3341_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_3341_1_202 ec8799_3341_1_18 ec8799_3341_1_60 (nat_lit 6) (ec8799_3341_1_199 (nat_lit 1) ec8799_3341_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec8799_3341_1_293)) (ec8799_3341_1_204 ec8799_3341_1_11 ec8799_3341_1_19 ec8799_3341_1_101 ec8799_3341_1_198) ec8799_3341_1_87))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_3341_1_242 ec8799_3341_1_111 ec8799_3341_1_20 ec8799_3341_1_200 ec8799_3341_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec8799_3341_1_242 ec8799_3341_1_53 ec8799_3341_1_19 ec8799_3341_1_118 ec8799_3341_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_3341_1_242 ec8799_3341_1_16 ec8799_3341_1_102 (nat_lit 6) (ec8799_3341_1_243 (nat_lit 1) ec8799_3341_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) ec8799_3341_1_387)) (ec8799_3341_1_243 ec8799_3341_1_30 ec8799_3341_1_19 ec8799_3341_1_158 ec8799_3341_1_245)) (ec8799_3341_1_244 ec8799_3341_1_6 ec8799_3341_1_20 ec8799_3341_1_94 ec8799_3341_1_344) ec8799_3341_1_127)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec8799_3341_1_107 ec8799_3341_1_20 ec8799_3341_1_163)) (ec8799_3341_1_482 p)) (ec8799_3341_1_485 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_3341_1_269 p) (ec8799_3341_1_99 p) (ec8799_3341_1_192 p) ec8799_3341_1_112 ec8799_3341_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_3341_1_269 p) (ec8799_3341_1_73 p) ec8799_3341_1_104 (nat_lit 500) (ec8799_3341_1_272 p ec8799_3341_1_10 (ec8799_3341_1_73 p) (ec8799_3341_1_212 p) (ec8799_3341_1_273 p))) (ec8799_3341_1_271 p (nat_lit 1) (ec8799_3341_1_192 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004)) (ec8799_3341_1_377 p)) (ec8799_3341_1_148 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec8799_3341_1_196 p) (ec8799_3341_1_192 p) (ec8799_3341_1_282 p))) (ec8799_3341_1_489 p))))

private theorem ec8799_3341_1_615 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_427) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_427 Bool.false (nat_lit 31) (ec8799_3341_1_610 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_616 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_201 Bit ec_h1 p n) (ec8799_3341_1_209 Bit ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_357 ec8799_3341_1_363) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_559 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_544 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_617 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_357 ec8799_3341_1_363) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_616 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3341_1_188 Bit ec_h1 p n) (ec8799_3341_1_206 Bit ec_h1 p n) (ec8799_3341_1_139 Bit ec_h1 p n))

private theorem ec8799_3341_1_618 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 3167)) ec8799_3341_1_349) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_349 Bool.false (nat_lit 3167) (ec8799_3341_1_614 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_619 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_203) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_203 ec8799_3341_1_20 (ec8799_3341_1_456 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_613 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_620 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_203) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_203 ec8799_3341_1_20 (ec8799_3341_1_456 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_613 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_621 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_203 (ec8799_3341_1_456 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_203 ec8799_3341_1_20 (ec8799_3341_1_456 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_613 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_622 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_425) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_425 Bool.false (nat_lit 31) (ec8799_3341_1_617 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_623 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_107 ec8799_3341_1_309 → @Eq Real ec8799_3341_1_107 ec8799_3341_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_329 ec8799_3341_1_309) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_20 ec8799_3341_1_107 ec8799_3341_1_329 ec8799_3341_1_309 (ec8799_3341_1_619 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_624 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_54 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_185) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_185 (ec8799_3341_1_54 n) (ec8799_3341_1_452 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_621 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_625 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_54 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_185) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_185 (ec8799_3341_1_54 n) (ec8799_3341_1_452 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_621 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_626 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_185 (ec8799_3341_1_452 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_185 (ec8799_3341_1_54 n) (ec8799_3341_1_452 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_621 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_627 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_151 Bit ec_h1 p) ec8799_3341_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_54 n) (ec8799_3341_1_151 Bit ec_h1 p)) (Nat.add ec8799_3341_1_326 ec8799_3341_1_365) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_513 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_54 n) (ec8799_3341_1_151 Bit ec_h1 p) ec8799_3341_1_326 ec8799_3341_1_365 (ec8799_3341_1_625 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_628 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_264 p C)) ec8799_3341_1_330 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_54 n) (ec8799_3341_1_264 p C))) (Nat.add ec8799_3341_1_325 ec8799_3341_1_330) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_509 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_54 n) (ec8799_3341_1_264 p C) ec8799_3341_1_325 ec8799_3341_1_330 (ec8799_3341_1_624 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_629 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_216 p C) (ec8799_3341_1_255 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_426 ec8799_3341_1_372) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_609 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_288 (ec8799_3341_1_216 p C) (ec8799_3341_1_500 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_523 X Bit ec_h0 ec_h1 p C n))

private theorem ec8799_3341_1_630 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_283 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_176) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_176 (ec8799_3341_1_283 p C n) (ec8799_3341_1_440 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_626 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_631 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_176 (ec8799_3341_1_440 X Bit ec_h0 ec_h1 p C n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_176 (ec8799_3341_1_283 p C n) (ec8799_3341_1_440 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_626 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_632 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_283 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_176) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_176 (ec8799_3341_1_283 p C n) (ec8799_3341_1_440 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_626 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_633 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_426 ec8799_3341_1_372) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_629 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_78 p (ec8799_3341_1_146 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_15 C) ec8799_3341_1_81) (ec8799_3341_1_216 p C) (ec8799_3341_1_255 p C) (ec8799_3341_1_218 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec8799_3341_1_61 p) (ec8799_3341_1_15 C) ec8799_3341_1_81 (ec8799_3341_1_161 p C) (ec8799_3341_1_184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_3341_1_135 p (ec8799_3341_1_15 C)) (ec8799_3341_1_161 p C) (ec8799_3341_1_225 p C) (ec8799_3341_1_76 p (ec8799_3341_1_15 C) (ec8799_3341_1_170 p) (ec8799_3341_1_155 C) (ec8799_3341_1_225 p C) (ec8799_3341_1_80 p) (ec8799_3341_1_23 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec8799_3341_1_15 C) (ec8799_3341_1_170 p) ec8799_3341_1_41 (ec8799_3341_1_170 p) (ec8799_3341_1_175 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3341_1_15 C) (ec8799_3341_1_61 p) (ec8799_3341_1_155 C) (ec8799_3341_1_170 p) (ec8799_3341_1_225 p C) (ec8799_3341_1_23 C) (ec8799_3341_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_3341_1_15 C) ec8799_3341_1_41 (ec8799_3341_1_170 p) (ec8799_3341_1_170 p) (ec8799_3341_1_177 p)))) (ec8799_3341_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add C ec8799_3341_1_34))

private theorem ec8799_3341_1_634 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) ec8799_3341_1_322 → @LT.lt Real Real.instLT (ec8799_3341_1_283 p C n) (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_324 ec8799_3341_1_322) Bool.true :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_515 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_283 p C n) (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) ec8799_3341_1_324 ec8799_3341_1_322 (ec8799_3341_1_632 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_635 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_167) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_167 (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_422 p C) (ec8799_3341_1_631 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_636 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_167 (ec8799_3341_1_422 p C) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_167 (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_422 p C) (ec8799_3341_1_631 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_637 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_167) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_167 (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_422 p C) (ec8799_3341_1_631 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_638 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 3199)) ec8799_3341_1_453) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_453 Bool.false (nat_lit 3199) (ec8799_3341_1_633 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_639 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n)) (Nat.add ec8799_3341_1_356 ec8799_3341_1_358) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_566 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_558 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_640 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p)) (Nat.add ec8799_3341_1_369 ec8799_3341_1_338) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_534 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_594 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_641 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_154) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_154 (ec8799_3341_1_195 p) (ec8799_3341_1_397 p C) (ec8799_3341_1_636 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_642 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_154 (ec8799_3341_1_397 p C) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_154 (ec8799_3341_1_195 p) (ec8799_3341_1_397 p C) (ec8799_3341_1_636 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_643 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_195 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_154) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_154 (ec8799_3341_1_195 p) (ec8799_3341_1_397 p C) (ec8799_3341_1_636 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_644 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) ec8799_3341_1_353 → @Eq Real (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_321 ec8799_3341_1_353) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) ec8799_3341_1_321 ec8799_3341_1_353 (ec8799_3341_1_635 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_645 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_140 (ec8799_3341_1_380 p) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_140 (ec8799_3341_1_173 p C) (ec8799_3341_1_380 p) (ec8799_3341_1_642 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_646 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_173 p C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_140) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_140 (ec8799_3341_1_173 p C) (ec8799_3341_1_380 p) (ec8799_3341_1_642 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_647 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_173 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_140) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_140 (ec8799_3341_1_173 p C) (ec8799_3341_1_380 p) (ec8799_3341_1_642 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_648 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_193 p) ec8799_3341_1_348 → @Eq Real (ec8799_3341_1_195 p) (ec8799_3341_1_193 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_319 ec8799_3341_1_348) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_195 p) (ec8799_3341_1_193 p) ec8799_3341_1_319 ec8799_3341_1_348 (ec8799_3341_1_643 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_649 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_134 (ec8799_3341_1_343 p) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_134 (ec8799_3341_1_196 p) (ec8799_3341_1_343 p) (ec8799_3341_1_645 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_650 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_196 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_134) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_134 (ec8799_3341_1_196 p) (ec8799_3341_1_343 p) (ec8799_3341_1_645 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_651 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_134) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_134 (ec8799_3341_1_196 p) (ec8799_3341_1_343 p) (ec8799_3341_1_645 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_652 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_171 p C) ec8799_3341_1_342 → @Eq Real (ec8799_3341_1_173 p C) (ec8799_3341_1_171 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_316 ec8799_3341_1_342) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_514 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_173 p C) (ec8799_3341_1_171 p C) ec8799_3341_1_316 ec8799_3341_1_342 (ec8799_3341_1_646 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_653 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec8799_3341_1_74 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_109) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_109 (ec8799_3341_1_74 p) ec8799_3341_1_317 (ec8799_3341_1_649 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_654 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_109 ec8799_3341_1_317 :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_109 (ec8799_3341_1_74 p) ec8799_3341_1_317 (ec8799_3341_1_649 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_655 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_74 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_109) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_109 (ec8799_3341_1_74 p) ec8799_3341_1_317 (ec8799_3341_1_649 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_656 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_61 p) ec8799_3341_1_360 → @LE.le Real Real.instLE (ec8799_3341_1_196 p) (ec8799_3341_1_61 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_313 ec8799_3341_1_360) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_196 p) (ec8799_3341_1_61 p) ec8799_3341_1_313 ec8799_3341_1_360 (ec8799_3341_1_650 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_657 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_96) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_96 ec8799_3341_1_107 ec8799_3341_1_289 (ec8799_3341_1_654 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_658 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_96 ec8799_3341_1_289 :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_96 ec8799_3341_1_107 ec8799_3341_1_289 (ec8799_3341_1_654 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_659 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_96) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_96 ec8799_3341_1_107 ec8799_3341_1_289 (ec8799_3341_1_654 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_660 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_73 p) ec8799_3341_1_338 → @LE.le Real Real.instLE (ec8799_3341_1_74 p) (ec8799_3341_1_73 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_312 ec8799_3341_1_338) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_74 p) (ec8799_3341_1_73 p) ec8799_3341_1_312 ec8799_3341_1_338 (ec8799_3341_1_653 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_661 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_66 ec8799_3341_1_274 :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_66 ec8799_3341_1_18 ec8799_3341_1_274 (ec8799_3341_1_658 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_662 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_66) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_66 ec8799_3341_1_18 ec8799_3341_1_274 (ec8799_3341_1_658 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_663 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_66) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_66 ec8799_3341_1_18 ec8799_3341_1_274 (ec8799_3341_1_658 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_664 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_74 p) ec8799_3341_1_311 → @LE.le Real Real.instLE ec8799_3341_1_107 (ec8799_3341_1_74 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_310 ec8799_3341_1_311) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_107 (ec8799_3341_1_74 p) ec8799_3341_1_310 ec8799_3341_1_311 (ec8799_3341_1_657 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_665 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_31) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_31 ec8799_3341_1_16 ec8799_3341_1_239 (ec8799_3341_1_661 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_666 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_31 ec8799_3341_1_239 :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_31 ec8799_3341_1_16 ec8799_3341_1_239 (ec8799_3341_1_661 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_667 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_31) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_31 ec8799_3341_1_16 ec8799_3341_1_239 (ec8799_3341_1_661 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_668 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3341_1_18) (Nat.mul (nat_lit 256) ec8799_3341_1_304) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_510 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_18 ec8799_3341_1_304 (nat_lit 256) (ec8799_3341_1_662 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_669 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3341_1_18)) (Nat.mul (nat_lit 6) ec8799_3341_1_305) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_516 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_18 ec8799_3341_1_305 (nat_lit 6) (ec8799_3341_1_663 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_670 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_14 ec8799_3341_1_116 :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_507 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_14 ec8799_3341_1_179 ec8799_3341_1_116 (ec8799_3341_1_666 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_671 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 ec8799_3341_1_14) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_14 ec8799_3341_1_179 ec8799_3341_1_116 (ec8799_3341_1_666 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_672 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_179) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 ec8799_3341_1_14) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_14 ec8799_3341_1_179 ec8799_3341_1_116 (ec8799_3341_1_666 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_673 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3341_1_16)) (Nat.mul (nat_lit 6) ec8799_3341_1_301) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_516 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_16 ec8799_3341_1_301 (nat_lit 6) (ec8799_3341_1_667 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_674 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_19 ec8799_3341_1_332 → @Eq Real ec8799_3341_1_19 ec8799_3341_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_307 ec8799_3341_1_332) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_39 ec8799_3341_1_19 ec8799_3341_1_307 ec8799_3341_1_332 (ec8799_3341_1_669 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_675 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3341_1_291 (nat_lit 1)) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_505 X Bit ec_h0 ec_h1 p C n (nat_lit 1) ec8799_3341_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 363850384)) (ec8799_3341_1_670 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_676 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)) ec8799_3341_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3341_1_291 (nat_lit 1)) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_506 X Bit ec_h0 ec_h1 p C n (nat_lit 1) ec8799_3341_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 363850384)) (ec8799_3341_1_670 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_677 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3341_1_179)) (Nat.mul (nat_lit 594) ec8799_3341_1_298) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_516 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_179 ec8799_3341_1_298 (nat_lit 594) (ec8799_3341_1_672 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_678 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_16 ec8799_3341_1_302 → @Eq Real ec8799_3341_1_16 ec8799_3341_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_298 ec8799_3341_1_302) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_179 ec8799_3341_1_16 ec8799_3341_1_298 ec8799_3341_1_302 (ec8799_3341_1_672 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_679 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_3341_1_19) ec8799_3341_1_333 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3341_1_53 ec8799_3341_1_19)) (Nat.add ec8799_3341_1_306 ec8799_3341_1_333) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_509 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_53 ec8799_3341_1_19 ec8799_3341_1_306 ec8799_3341_1_333 (ec8799_3341_1_673 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_680 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_179 ec8799_3341_1_299 → @Eq Real ec8799_3341_1_179 ec8799_3341_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_296 ec8799_3341_1_299) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_41 ec8799_3341_1_179 ec8799_3341_1_296 ec8799_3341_1_299 (ec8799_3341_1_675 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_681 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_55 ec8799_3341_1_308 → @LE.le Real Real.instLE ec8799_3341_1_186 ec8799_3341_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_300 ec8799_3341_1_308) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_512 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_186 ec8799_3341_1_55 ec8799_3341_1_300 ec8799_3341_1_308 (ec8799_3341_1_677 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_682 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_195 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_368 ec8799_3341_1_318) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_535 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_641 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_683 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_54 n) (ec8799_3341_1_151 Bit ec_h1 p)) (Nat.add ec8799_3341_1_326 ec8799_3341_1_365) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_627 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_540 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_684 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add (nat_lit 0) ec8799_3341_1_295) Bool.true :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_515 X Bit ec_h0 ec_h1 p C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_3341_1_41 (nat_lit 0) ec8799_3341_1_295 (ec8799_3341_1_518 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_676 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_685 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add (nat_lit 0) ec8799_3341_1_295) Bool.true :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_684 X Bit ec_h0 ec_h1 p C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec8799_3341_1_686 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_174 Bit ec_h1 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_73 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_367 ec8799_3341_1_423) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_539 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_640 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_687 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31872449)) ec8799_3341_1_297) Bool.true :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_297 Bool.true (nat_lit 31872449) (ec8799_3341_1_685 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_688 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_171 p C) (ec8799_3341_1_161 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_339 ec8799_3341_1_346) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_593 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_585 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_689 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_339 ec8799_3341_1_346) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_688 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_57 p C).2.2.1

private theorem ec8799_3341_1_690 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_193 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_3341_1_73 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_347 ec8799_3341_1_340) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_582 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_597 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_691 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_347 ec8799_3341_1_340) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_690 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_56 p ec8799_3341_1_36 ((by decide +kernel))).2.2.1

private theorem ec8799_3341_1_692 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_415) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_415 Bool.false (nat_lit 31) (ec8799_3341_1_689 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_693 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_435 ec8799_3341_1_454) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_555 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_638 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_694 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_417) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_417 Bool.false (nat_lit 31) (ec8799_3341_1_691 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_695 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_418 ec8799_3341_1_420) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_418 ec8799_3341_1_420 Bool.false Bool.false (ec8799_3341_1_692 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_696 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_264 p C) (ec8799_3341_1_257 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_350 ec8799_3341_1_331) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_576 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_611 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_697 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_350 ec8799_3341_1_331) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_696 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_229 p C).2.1

private theorem ec8799_3341_1_698 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_412) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_412 Bool.false (nat_lit 31) (ec8799_3341_1_697 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_699 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE (ec8799_3341_1_196 p) (ec8799_3341_1_61 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_313 ec8799_3341_1_360) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_656 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_553 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_700 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_414 ec8799_3341_1_428) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_414 ec8799_3341_1_428 Bool.false Bool.false (ec8799_3341_1_698 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_701 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_313 ec8799_3341_1_360) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_699 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_489 p)

private theorem ec8799_3341_1_702 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_321 ec8799_3341_1_353) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_644 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_567 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_703 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_431 ec8799_3341_1_429) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_591 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_615 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_704 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_321 ec8799_3341_1_353) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_702 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_237 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_190 X Bit ec_h0 ec_h1 p n))

private theorem ec8799_3341_1_705 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 3199)) ec8799_3341_1_406) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_406 Bool.false (nat_lit 3199) (ec8799_3341_1_701 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_706 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_173 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_355 ec8799_3341_1_315) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_565 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_647 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_707 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_192 p) (ec8799_3341_1_99 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_341 ec8799_3341_1_335) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_603 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_599 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_708 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_341 ec8799_3341_1_335) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_707 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_148 p)

private theorem ec8799_3341_1_709 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_241 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_86 X ec_h0) (ec8799_3341_1_201 Bit ec_h1 p n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_354 ec8799_3341_1_424) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_571 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_639 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_710 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_407) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_407 Bool.false (nat_lit 31) (ec8799_3341_1_704 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_711 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_449 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_409 ec8799_3341_1_449) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_409 ec8799_3341_1_449 Bool.false Bool.false (ec8799_3341_1_705 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_712 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_470 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_464 ec8799_3341_1_470) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_464 ec8799_3341_1_470 Bool.false Bool.false (ec8799_3341_1_703 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_713 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 3199)) ec8799_3341_1_411) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_411 Bool.false (nat_lit 3199) (ec8799_3341_1_708 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_714 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_410 ec8799_3341_1_413) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_410 ec8799_3341_1_413 Bool.false Bool.false (ec8799_3341_1_710 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_715 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_195 p) (ec8799_3341_1_193 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_319 ec8799_3341_1_348) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_648 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_577 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_716 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_319 ec8799_3341_1_348) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_715 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3341_1_183 p) (ec8799_3341_1_182 p) (ec8799_3341_1_1 p ec8799_3341_1_36))

private theorem ec8799_3341_1_717 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_67 n (ec8799_3341_1_151 Bit ec_h1 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_361 ec8799_3341_1_419) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_549 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_683 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_718 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_403) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_403 Bool.false (nat_lit 31) (ec8799_3341_1_716 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_719 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_173 p C) (ec8799_3341_1_171 p C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_316 ec8799_3341_1_342) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_652 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_590 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_720 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_316 ec8799_3341_1_342) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_719 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_3341_1_159 p C) (ec8799_3341_1_156 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) C))

private theorem ec8799_3341_1_721 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_54 n) (ec8799_3341_1_264 p C))) (Nat.add ec8799_3341_1_325 ec8799_3341_1_330) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_628 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_612 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_722 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31)) ec8799_3341_1_400) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_400 Bool.false (nat_lit 31) (ec8799_3341_1_720 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_723 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (ec8799_3341_1_283 p C n) ec8799_3341_1_323 → @Eq Real (ec8799_3341_1_283 p C n) (ec8799_3341_1_67 n (ec8799_3341_1_264 p C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_401 ec8799_3341_1_323) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_67 n (ec8799_3341_1_264 p C)) (ec8799_3341_1_283 p C n) ec8799_3341_1_401 ec8799_3341_1_323 (ec8799_3341_1_721 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_724 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_404 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_402 ec8799_3341_1_404) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_402 ec8799_3341_1_404 Bool.false Bool.false (ec8799_3341_1_722 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_725 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE (ec8799_3341_1_74 p) (ec8799_3341_1_73 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_312 ec8799_3341_1_338) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_660 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_594 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_726 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_196 p) (ec8799_3341_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_336 ec8799_3341_1_314) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_605 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_651 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_727 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_336 ec8799_3341_1_314) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_726 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_282 p)

private theorem ec8799_3341_1_728 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_312 ec8799_3341_1_338) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_725 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_485 p)

private theorem ec8799_3341_1_729 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 3199)) ec8799_3341_1_396) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_396 Bool.false (nat_lit 3199) (ec8799_3341_1_727 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_730 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 1599871)) ec8799_3341_1_395) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_395 Bool.false (nat_lit 1599871) (ec8799_3341_1_728 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_731 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LT.lt Real Real.instLT (ec8799_3341_1_283 p C n) (ec8799_3341_1_233 X Bit ec_h0 ec_h1 p n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_324 ec8799_3341_1_322) Bool.true :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_634 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_637 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_732 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real ec8799_3341_1_19 ec8799_3341_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_307 ec8799_3341_1_332) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_674 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_607 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_733 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_307 ec8799_3341_1_332) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_732 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_87

private theorem ec8799_3341_1_734 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real ec8799_3341_1_107 ec8799_3341_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_329 ec8799_3341_1_309) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_623 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_659 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_735 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_329 ec8799_3341_1_309) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_734 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_163

private theorem ec8799_3341_1_736 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3341_1_53 ec8799_3341_1_19)) (Nat.add ec8799_3341_1_306 ec8799_3341_1_333) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_679 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_608 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_737 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 1599871)) ec8799_3341_1_391) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_391 Bool.false (nat_lit 1599871) (ec8799_3341_1_733 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_738 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 1599871)) ec8799_3341_1_388) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_388 Bool.false (nat_lit 1599871) (ec8799_3341_1_735 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_739 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_20 ec8799_3341_1_328 → @Eq Real ec8799_3341_1_20 ec8799_3341_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_389 ec8799_3341_1_328) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_508 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_111 ec8799_3341_1_20 ec8799_3341_1_389 ec8799_3341_1_328 (ec8799_3341_1_736 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_740 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE ec8799_3341_1_107 (ec8799_3341_1_74 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_310 ec8799_3341_1_311) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_664 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_655 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_741 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_310 ec8799_3341_1_311) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_740 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_482 p)

private theorem ec8799_3341_1_742 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 1599871)) ec8799_3341_1_385) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_385 Bool.false (nat_lit 1599871) (ec8799_3341_1_741 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_743 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_398 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_386 ec8799_3341_1_398) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_386 ec8799_3341_1_398 Bool.false Bool.false (ec8799_3341_1_742 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_744 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real ec8799_3341_1_16 ec8799_3341_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_298 ec8799_3341_1_302) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_678 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_665 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_745 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_298 ec8799_3341_1_302) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_744 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec8799_3341_1_746 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_414 ec8799_3341_1_428) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_700 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_622 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_747 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Real Real.instLE ec8799_3341_1_186 ec8799_3341_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_300 ec8799_3341_1_308) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_681 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_668 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_748 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 9599231)) ec8799_3341_1_381) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_381 Bool.false (nat_lit 9599231) (ec8799_3341_1_745 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_749 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_300 ec8799_3341_1_308) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_747 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_128

private theorem ec8799_3341_1_750 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real ec8799_3341_1_179 ec8799_3341_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_296 ec8799_3341_1_299) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_680 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_671 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_751 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_296 ec8799_3341_1_299) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_750 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_228

private theorem ec8799_3341_1_752 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 37496)) ec8799_3341_1_383) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_383 Bool.false (nat_lit 37496) (ec8799_3341_1_749 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_753 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 31872449)) ec8799_3341_1_378) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_378 Bool.false (nat_lit 31872449) (ec8799_3341_1_751 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_754 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_384 ec8799_3341_1_390) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_384 ec8799_3341_1_390 Bool.false Bool.false (ec8799_3341_1_752 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_755 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_399 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_379 ec8799_3341_1_399) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_379 ec8799_3341_1_399 Bool.false Bool.false (ec8799_3341_1_753 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_756 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real (ec8799_3341_1_283 p C n) (ec8799_3341_1_67 n (ec8799_3341_1_264 p C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_401 ec8799_3341_1_323) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_723 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_630 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_757 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_418 ec8799_3341_1_420) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_695 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_694 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_758 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @Eq Real ec8799_3341_1_20 ec8799_3341_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_389 ec8799_3341_1_328) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_739 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_620 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_759 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_389 ec8799_3341_1_328) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_758 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_127

private theorem ec8799_3341_1_760 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_460 ec8799_3341_1_462) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_460 ec8799_3341_1_462 Bool.false Bool.false (ec8799_3341_1_757 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_761 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ (nat_lit 1599871)) ec8799_3341_1_436) Bool.false :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_436 Bool.false (nat_lit 1599871) (ec8799_3341_1_759 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_762 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_437 ec8799_3341_1_393) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_437 ec8799_3341_1_393 Bool.false Bool.false (ec8799_3341_1_761 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_763 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_464 ec8799_3341_1_470) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_712 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_693 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_764 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_433 ec8799_3341_1_382) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_575 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_748 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_765 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_457 ec8799_3341_1_444) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_457 ec8799_3341_1_444 Bool.false Bool.false (ec8799_3341_1_764 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_766 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_410 ec8799_3341_1_413) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_714 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_713 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_767 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_402 ec8799_3341_1_404) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_724 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_718 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_768 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_455 ec8799_3341_1_458) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_455 ec8799_3341_1_458 Bool.false Bool.false (ec8799_3341_1_767 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_769 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_386 ec8799_3341_1_398) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_743 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_730 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_770 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_379 ec8799_3341_1_399) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_755 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_729 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_771 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_384 ec8799_3341_1_390) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_754 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_738 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_772 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_437 ec8799_3341_1_393) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_762 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_737 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_773 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_448 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_461 ec8799_3341_1_448) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_461 ec8799_3341_1_448 Bool.false Bool.false (ec8799_3341_1_772 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_774 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_460 ec8799_3341_1_462) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_760 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_746 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_775 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_481 ec8799_3341_1_491) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_481 ec8799_3341_1_491 Bool.false Bool.false (ec8799_3341_1_774 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_776 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_455 ec8799_3341_1_458) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_768 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_766 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_777 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_457 ec8799_3341_1_444) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_765 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_771 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_778 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_474 ec8799_3341_1_476) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_474 ec8799_3341_1_476 Bool.false Bool.false (ec8799_3341_1_777 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_779 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_481 ec8799_3341_1_491) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_775 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_763 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_780 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_461 ec8799_3341_1_448) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_773 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_769 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_781 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_474 ec8799_3341_1_476) (Bool.or Bool.false Bool.false) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_778 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_780 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_782 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) ec8799_3341_1_520 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_499 ec8799_3341_1_520) (Bool.or Bool.false Bool.true) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_499 ec8799_3341_1_520 Bool.false Bool.true (ec8799_3341_1_781 X Bit ec_h0 ec_h1 p C n)

private theorem ec8799_3341_1_783 :
    ∀ (X : Type) (ec_h0 : Fintype X) (y a b c : Real), @Eq Real (ec8799_3341_1_38 X ec_h0) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) c :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_64 X ec_h0

private theorem ec8799_3341_1_785 :
    ∀ (X : Type) (ec_h0 : Fintype X) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec8799_3341_1_41 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) ec8799_3341_1_41) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) c) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_130 X ec_h0

private theorem ec8799_3341_1_787 :
    ∀ (X : Type) (ec_h0 : Fintype X) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_88 X ec_h0

private theorem ec8799_3341_1_789 :
    ∀ (X : Type) (ec_h0 : Fintype X), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec8799_3341_1_7 X ec_h0)) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_21 X ec_h0

private theorem ec8799_3341_1_790 :
    ∀ (X : Type) (ec_h0 : Fintype X), @Eq Real (ec8799_3341_1_38 X ec_h0) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_75 X ec_h0

private theorem ec8799_3341_1_791 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_3341_1_141 Bit ec_h1 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_141 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_145 Bit ec_h1 p

private theorem ec8799_3341_1_795 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (ec8799_3341_1_51 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_51 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_51 Bit ec_h1) → @LE.le Real Real.instLE (ec8799_3341_1_51 Bit ec_h1) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_26 p) → @LE.le Real Real.instLE (ec8799_3341_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_51 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_51 Bit ec_h1) (ec8799_3341_1_26 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_51 Bit ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_26 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_147 Bit ec_h1 p

private theorem ec8799_3341_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_258 p C) → @LE.le Real Real.instLE (ec8799_3341_1_258 p C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_258 p C)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_276 p C n

private theorem ec8799_3341_1_800 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) ec8799_3341_1_41) (ec8799_3341_1_211 Bit ec_h1 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_211 Bit ec_h1 p)) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_334 Bit ec_h1 p n

private theorem ec8799_3341_1_802 :
    ∀ (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_141 Bit ec_h1 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_141 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_17 n) → @LE.le Real Real.instLE (ec8799_3341_1_17 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_141 Bit ec_h1 p) → @LE.le Real Real.instLE (ec8799_3341_1_141 Bit ec_h1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_141 Bit ec_h1 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_141 Bit ec_h1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_141 Bit ec_h1 p)))))))) :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_189 Bit ec_h1 p n

private theorem ec8799_3341_1_805 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_188 Bit ec_h1 p n) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_3341_1_188 Bit ec_h1 p n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_38 X ec_h0) → @LE.le Real Real.instLE (ec8799_3341_1_38 X ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_3341_1_188 Bit ec_h1 p n) → @LE.le Real Real.instLE (ec8799_3341_1_188 Bit ec_h1 p n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_188 Bit ec_h1 p n)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_38 X ec_h0) (ec8799_3341_1_188 Bit ec_h1 p n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_188 Bit ec_h1 p n)))))))) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_232 X Bit ec_h0 ec_h1 p n

private theorem ec8799_3341_1_811 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.add k l) (Bool.or s t) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_511 X Bit ec_h0 ec_h1 p C n

private theorem ec8799_3341_1_812 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_3341_1_504 X Bit ec_h0 ec_h1 p C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_517 X Bit ec_h0 ec_h1 p C n

private theorem ec8799_3341_1_813 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → @LT.lt Real Real.instLT (ec8799_3341_1_797 p C n) (ec8799_3341_1_808 X Bit ec_h0 ec_h1 p n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_3341_1_808 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_797 p C n) h

private theorem ec8799_3341_1_814 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_808 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_797 p C n) (ec8799_3341_1_808 X Bit ec_h0 ec_h1 p n) ((ec8799_3341_1_798 p C n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1 ((ec8799_3341_1_226 p C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)).1)) (ec8799_3341_1_813 X Bit ec_h0 ec_h1 p C n h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec8799_3341_1_808 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_190 X Bit ec_h0 ec_h1 p n))

private theorem ec8799_3341_1_815 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_814 X Bit ec_h0 ec_h1 p C n h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_3341_1_784 X ec_h0) (ec8799_3341_1_804 Bit ec_h1 p n) (ec8799_3341_1_801 Bit ec_h1 p n) (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n)) (ec8799_3341_1_139 Bit ec_h1 p n)))

private theorem ec8799_3341_1_816 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_801 Bit ec_h1 p n) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3341_1_801 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_801 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec8799_3341_1_787 X ec_h0 (ec8799_3341_1_801 Bit ec_h1 p n)).2.2.2.2.2.1 (ec8799_3341_1_789 X ec_h0)) (ec8799_3341_1_815 X Bit ec_h0 ec_h1 p C n h))

private theorem ec8799_3341_1_817 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_3341_1_17 n) (ec8799_3341_1_258 p C)) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ (ec8799_3341_1_270 p C n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3341_1_17 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_17 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_801 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_17 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_796 Bit ec_h1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_801 Bit ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_802 Bit ec_h1 p n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec8799_3341_1_126 Bit ec_h1 p)).1) (ec8799_3341_1_816 X Bit ec_h0 ec_h1 p C n h))) ((ec8799_3341_1_229 p C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_180 p) (ec8799_3341_1_25 p) (ec8799_3341_1_487 p) (ec8799_3341_1_205 p)))

private theorem ec8799_3341_1_818 :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_792 Bit ec_h1 p) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3341_1_792 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_792 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_806 X Bit ec_h0 ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_3341_1_794 X ec_h0 n) (ec8799_3341_1_792 Bit ec_h1 p)).2.2.2.2.2.1 ((ec8799_3341_1_787 X ec_h0 (ec8799_3341_1_17 n)).2.2.2.2.1 (ec8799_3341_1_789 X ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_806 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_815 X Bit ec_h0 ec_h1 p C n h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_806 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_3341_1_794 X ec_h0 n) (ec8799_3341_1_796 Bit ec_h1 p) (ec8799_3341_1_792 Bit ec_h1 p) (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_806 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_3341_1_194 X ec_h0 n (ec8799_3341_1_796 Bit ec_h1 p)) (ec8799_3341_1_809 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_810 X Bit ec_h0 ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3341_1_794 X ec_h0 n) (ec8799_3341_1_796 Bit ec_h1 p) (ec8799_3341_1_793 X ec_h0 n) (ec8799_3341_1_799 Bit ec_h1 p) (ec8799_3341_1_810 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_783 X ec_h0 (ec8799_3341_1_17 n) (ec8799_3341_1_786 X ec_h0) (ec8799_3341_1_152 n) (ec8799_3341_1_793 X ec_h0 n) (ec8799_3341_1_790 X ec_h0) (ec8799_3341_1_27 n) (ec8799_3341_1_785 X ec_h0 (ec8799_3341_1_152 n) (ec8799_3341_1_152 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_3341_1_152 n)))) (ec8799_3341_1_791 Bit ec_h1 p) (ec8799_3341_1_69 X ec_h0 (ec8799_3341_1_152 n) (ec8799_3341_1_799 Bit ec_h1 p) (ec8799_3341_1_803 Bit ec_h1 p n) (ec8799_3341_1_800 Bit ec_h1 p n))) (ec8799_3341_1_783 X ec_h0 (ec8799_3341_1_801 Bit ec_h1 p n) (ec8799_3341_1_786 X ec_h0) (ec8799_3341_1_803 Bit ec_h1 p n) (ec8799_3341_1_810 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_790 X ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_3341_1_17 n) (ec8799_3341_1_796 Bit ec_h1 p) (ec8799_3341_1_152 n) (ec8799_3341_1_799 Bit ec_h1 p) (ec8799_3341_1_803 Bit ec_h1 p n) (ec8799_3341_1_27 n) (ec8799_3341_1_791 Bit ec_h1 p) (ec8799_3341_1_800 Bit ec_h1 p n)) (ec8799_3341_1_785 X ec_h0 (ec8799_3341_1_803 Bit ec_h1 p n) (ec8799_3341_1_803 Bit ec_h1 p n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_3341_1_803 Bit ec_h1 p n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_3341_1_806 X Bit ec_h0 ec_h1 p n)) (ec8799_3341_1_43 Bit ec_h1 p)))))

private theorem ec8799_3341_1_819_q846_oai :
    ∀ (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat), @LE.le Nat instLENat (@Fintype.card X ec_h0) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) C) → @LE.le Nat instLENat (@Fintype.card Bit ec_h1) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n)) → False :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (hX : @LE.le Nat instLENat (@Fintype.card X ec_h0) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) C)) (hBit : @LE.le Nat instLENat (@Fintype.card Bit ec_h1) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (h : Not (@LE.le Real Real.instLE (ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_281 p C n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n) (Nat.add ec8799_3341_1_521 ec8799_3341_1_522) (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_521 ec8799_3341_1_522 Bool.true Bool.true (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_496 ec8799_3341_1_519 Bool.true Bool.false (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_469 ec8799_3341_1_477 Bool.true Bool.false (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_441 ec8799_3341_1_443 Bool.true Bool.false (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_421 ec8799_3341_1_303 Bool.false Bool.true (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_416 Bool.false (nat_lit 31) (ec8799_3341_1_682 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3341_1_788 Bit ec_h1) (ec8799_3341_1_183 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_3341_1_2 Bit ec_h1) (ec8799_3341_1_165 p) hBit) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3341_1_788 Bit ec_h1) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_788 Bit ec_h1) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_792 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_788 Bit ec_h1) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_26 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_792 Bit ec_h1 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_795 Bit ec_h1 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)).1) (ec8799_3341_1_818 X Bit ec_h0 ec_h1 p C n h)))))) (ec8799_3341_1_687 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_770 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_776 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_779 X Bit ec_h0 ec_h1 p C n)) (ec8799_3341_1_782 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_479 ec8799_3341_1_492 Bool.false Bool.true (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_467 ec8799_3341_1_442 Bool.false Bool.false (ec8799_3341_1_711 X Bit ec_h0 ec_h1 p C n (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_447 Bool.false (nat_lit 31) (ec8799_3341_1_709 X Bit ec_h0 ec_h1 p C n ((ec8799_3341_1_805 X Bit ec_h0 ec_h1 p n).2.2.2.2.1 (ec8799_3341_1_814 X Bit ec_h0 ec_h1 p C n h))))) (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_408 ec8799_3341_1_352 Bool.false Bool.false (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_405 Bool.false (nat_lit 31) (ec8799_3341_1_706 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_3341_1_784 X ec_h0) (ec8799_3341_1_159 p C) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_3341_1_7 X ec_h0) (ec8799_3341_1_142 p C) hX) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_3341_1_784 X ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_784 X ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_784 X ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_3341_1_804 Bit ec_h1 p n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_3341_1_807 X Bit ec_h0 ec_h1 p n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec8799_3341_1_805 X Bit ec_h0 ec_h1 p n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec8799_3341_1_172 Bit ec_h1 p n)).1) (ec8799_3341_1_814 X Bit ec_h0 ec_h1 p C n h)))))) (ec8799_3341_1_618 X Bit ec_h0 ec_h1 p C n))) (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_472 ec8799_3341_1_463 Bool.false Bool.true (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_446 ec8799_3341_1_451 Bool.false Bool.false (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_445 Bool.false (nat_lit 31) (ec8799_3341_1_717 X Bit ec_h0 ec_h1 p C n ((ec8799_3341_1_802 Bit ec_h1 p n).2.2.2.2.1 (ec8799_3341_1_816 X Bit ec_h0 ec_h1 p C n h)))) (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_450 Bool.false (nat_lit 31) (ec8799_3341_1_686 X Bit ec_h0 ec_h1 p C n ((ec8799_3341_1_795 Bit ec_h1 p).2.2.2.2.1 (ec8799_3341_1_818 X Bit ec_h0 ec_h1 p C n h))))) (ec8799_3341_1_811 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_394 ec8799_3341_1_439 Bool.true Bool.false (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_392 Bool.true (nat_lit 31) (ec8799_3341_1_731 X Bit ec_h0 ec_h1 p C n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec8799_3341_1_797 p C n) (ec8799_3341_1_808 X Bit ec_h0 ec_h1 p n) (ec8799_3341_1_813 X Bit ec_h0 ec_h1 p C n h) (ec8799_3341_1_817 X Bit ec_h0 ec_h1 p C n h)))) (ec8799_3341_1_812 X Bit ec_h0 ec_h1 p C n ec8799_3341_1_438 Bool.false (nat_lit 31) (ec8799_3341_1_756 X Bit ec_h0 ec_h1 p C n ((ec8799_3341_1_798 p C n).2.2.2.2.2.2.1 (ec8799_3341_1_817 X Bit ec_h0 ec_h1 p C n h))))))))) ((by decide +kernel))

/-! ### Pad tensor -/

/-! ### Width-cost estimates -/

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_819_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_819_q846_oai
